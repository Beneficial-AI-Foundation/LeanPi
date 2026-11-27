import LeanPi.RpcViews
import LeanPi.Tools.Bash
import LeanPi.Compat.Json

namespace LeanPi.Rpc
open Lean System Interactive Provider.Http

private structure Command where
  kind : String
  id : Option String
  json : Json

private def Command.parse (json : Json) : Except String Command := do
  let kind ← json.getObjValAs? String "type"
  let id ← if (json.getObjVal? "id").isOk then some <$> json.getObjValAs? String "id" else pure none
  return { kind, id, json }

private def Command.require [FromJson α] (cmd : Command) (name : String) : IO α :=
  match cmd.json.getObjValAs? α name with
  | .ok value => pure value
  | .error _ => throw (IO.userError s!"Invalid or missing {name}")

private def Command.readOptional [FromJson α] (cmd : Command) (name : String) : IO (Option α) :=
  if (cmd.json.getObjVal? name).isOk then some <$> cmd.require name else pure none

private def Command.respond (cmd : Command) (rt : Runtime) (data : Option Json := none)
    (error : Option String := none) : IO Unit :=
  rt.emit (typed "response" ([field "command" cmd.kind, field "success" error.isNone] ++
    optional "id" cmd.id ++ optional "data" data ++ optional "error" error))

private structure Jobs where
  active : IO.Ref (Option (Task (Except IO.Error Unit)))
  shells : IO.Ref (Array (IO.Ref Bool × Task (Except IO.Error Unit)))

private def Jobs.stop (jobs : Jobs) (rt : Runtime) : IO Unit := do
  rt.abort
  if let some task ← jobs.active.get then
    IO.ofExcept (← IO.wait task)
    jobs.active.set none

private def Jobs.stopShells (jobs : Jobs) : IO Unit := do
  let shells ← jobs.shells.get
  for (cancel, _) in shells do cancel.set true
  let results ← shells.mapM fun (_, task) => IO.wait task
  jobs.shells.set #[]
  for result in results do IO.ofExcept result

private def object (key : String) (value : Json) : Json := Json.mkObj [(key, value)]

private def disposition (result : String) : Json := Json.mkObj [field "disposition" result]

private def startPrompt (rt : Runtime) (jobs : Jobs) (cmd : Command) (user : UserMessage) : IO Unit := do
  rt.preflight
  rt.cancelled.set false
  let acknowledged ← rt.queues.applyWith .start fun
    | .started => do
      try
        cmd.respond rt (some (disposition "started"))
        pure (some none)
      catch error => pure (some (some error))
    | _ => pure none
  match acknowledged with
  | none => throw (IO.userError "Agent is already processing.")
  | some (some error) =>
    discard (rt.queues.apply .abandon)
    throw error
  | some none => pure ()
  let task ← IO.asTask (prio := .dedicated) do
    try rt.submit user catch error =>
      (← IO.getStderr).putStrLn error.toString
      discard (rt.queues.apply (.fail false false))
      let aborted ← rt.cancelled.get
      rt.queues.applyWith (.emitOwed aborted) fun
        | .settled aborted => rt.emit (JsonMode.settled aborted)
        | _ => pure ()
  jobs.active.set (some task)

private def queuePrompt (rt : Runtime) (followUp : Bool) (user : UserMessage) : IO Json := do
  rt.queues.enqueue followUp user
  rt.queueUpdate
  return disposition "queued"

private def cancelledFalse : Json := Json.mkObj [field "cancelled" false]

private def forkTarget (saved : Session.State) (forkId : Option String) : IO (Option String × Option String) := do
  let some id := forkId.or saved.leaf |
    throw (IO.userError "Cannot clone session: no current entry selected")
  let some entry := saved.entries.find? (fun entry => str entry "id" == id) |
    throw (IO.userError "Invalid entry ID for forking")
  if forkId.isNone then
    if let some path := saved.path then
      unless ← path.pathExists do
        throw (IO.userError "This session has not been saved yet. Send a message before cloning or forking it.")
    return (some id, none)
  let .ok (.user user) := fromJson? (α := Message) (get entry "message") |
    throw (IO.userError "Invalid entry ID for forking")
  return ((entry.getObjValAs? (Option String) "parentId").toOption.join, some user.content.textValue)

private def changeThinking (rt : Runtime) (level : String) (model : Option Model := none) : IO Unit := do
  let changed ← rt.live.atomically do
    let live ← get
    let model := model.getD live.model
    let thinking := model.clamp level
    set (← remember { live with model, thinking })
    return if thinking != live.thinking then some thinking else none
  if let some level := changed then rt.emit (typed "thinking_level_changed" [field "level" level])

private def handle (rt : Runtime) (jobs : Jobs) (cmd : Command) : IO (Option Json) := do
  match cmd.kind with
  | "prompt" | "steer" | "follow_up" =>
    let text ← cmd.require "message"
    let raw : Array ContentBlock := (← cmd.readOptional "images").getD #[]
    let images ← raw.mapM fun
      | .image value => pure value
      | _ => throw (IO.userError "Invalid image")
    rt.lifecycle.atomically do
      if cmd.kind != "prompt" then
        return some (← queuePrompt rt (cmd.kind == "follow_up") (← rt.userMessage text images))
      if (← rt.queues.read).compacting then
        throw (IO.userError "Cannot submit a prompt while compaction is in progress. Wait for compaction to finish and retry.")
      let behavior : Option String ← cmd.readOptional "streamingBehavior"
      if behavior.any (!["steer", "followUp"].contains ·) then
        throw (IO.userError "Invalid streamingBehavior")
      let mut prompt := text
      if let some (command, args) := rt.command text then
        let some submitted ← Extension.runCommand command args rt.showExtensionMessage |
          return some (disposition "handled")
        prompt := submitted
      let user ← rt.userMessage prompt images
      match ← rt.queues.apply (.prompt (behavior.map (· == "followUp")) user) with
      | .queued =>
        rt.queueUpdate
        return some (disposition "queued")
      | .rejectedBusy => throw (IO.userError
          "Agent is already processing. Specify streamingBehavior ('steer' or 'followUp') to queue the message.")
      | _ =>
        startPrompt rt jobs cmd user
        return none
  | "abort" => jobs.stop rt; return none
  | "clear_queue" =>
    let old ← rt.queues.pending true
    rt.queueUpdate
    return some (Json.mkObj (queueFields old))
  | "get_state" => some <$> rt.stateJson
  | "get_messages" | "get_last_assistant_text" =>
    let messages ← IO.ofExcept (Session.messages (← rt.snapshot).saved)
    if cmd.kind == "get_messages" then return some (object "messages" (toJson (messages.map JsonMode.messageJson)))
    return some (Json.mkObj (optional "text" (lastText messages)))
  | "get_available_models" =>
    return some (object "models" (toJson ((← rt.models).map modelJson)))
  | "set_model" =>
    let provider : String ← cmd.require "provider"
    let id : String ← cmd.require "modelId"
    let some model := (← rt.models).find? (fun model => model.provider == provider && model.id == id) |
      throw (IO.userError s!"Model not found: {provider}/{id}")
    changeThinking rt (← rt.snapshot).thinking (some model)
    return some (modelJson model)
  | "cycle_model" =>
    let models ← rt.models
    if models.size < 2 then return some .null
    let live ← rt.snapshot
    let model := ((models.findIdx? (·.fullId == live.model.fullId)).map (· + 1)).getD 0
    let model := models[model % models.size]!
    changeThinking rt live.thinking (some model)
    return some (Json.mkObj [("model", modelJson model), field "thinkingLevel" (← rt.snapshot).thinking,
      field "isScoped" false])
  | "get_available_thinking_levels" => return some (object "levels" (toJson (← rt.snapshot).model.levels))
  | "set_thinking_level" =>
    let level ← cmd.require "level"
    unless thinkingLevels.contains level do throw (IO.userError "Unknown thinking level")
    changeThinking rt level
    return none
  | "cycle_thinking_level" =>
    let live ← rt.snapshot
    let levels := live.model.levels
    if levels.size < 2 then return some .null
    let current := (levels.findIdx? (· == live.thinking)).getD 0
    let level := levels[(current + 1) % levels.size]!
    changeThinking rt level
    return some (object "level" (toJson level))
  | "set_steering_mode" | "set_follow_up_mode" =>
    let mode : String ← cmd.require "mode"
    let mode : LeanPi.Agent.QueueMode ← match mode with
      | "all" => pure .all
      | "one-at-a-time" => pure .oneAtATime
      | _ => throw (IO.userError "Invalid queue mode")
    let key := if cmd.kind == "set_steering_mode" then "steeringMode" else "followUpMode"
    Settings.updateSettings rt.dir fun json => .ok (json.setObjVal! key (toJson (modeName mode)))
    rt.modes.modify fun (steering, followUp) =>
      if cmd.kind == "set_steering_mode" then (mode, followUp) else (steering, mode)
    return none
  | "set_auto_compaction" | "set_auto_retry" =>
    let enabled : Bool ← cmd.require "enabled"
    let isCompaction := cmd.kind == "set_auto_compaction"
    let group := if isCompaction then "compaction" else "retry"
    Settings.updateSettings rt.dir fun json => do
      let current ← match json.getObjVal? group with
        | .error _ => pure (Json.mkObj [])
        | .ok (.obj fields) => pure (Json.obj fields)
        | .ok _ => throw s!"Invalid {group} setting: expected an object"
      return json.setObjVal! group (current.setObjVal! "enabled" (toJson enabled))
    (if isCompaction then rt.autoCompact else rt.autoRetry).set (some enabled)
    return none
  | "abort_retry" =>
    if ← rt.retrying.get then rt.retryAborted.set true
    return none
  | "get_session_stats" => some <$> rt.stats
  | "export_html" => some <$> exportHtml (← rt.snapshot) (← cmd.readOptional "outputPath")
  | "get_fork_messages" =>
    let prompts := (← rt.snapshot).saved.entries.filterMap fun entry =>
      match fromJson? (α := Message) (get entry "message") with
      | .ok (.user user) =>
        let text := user.content.textValue
        if text.isEmpty then none else some (Json.mkObj [("entryId", get entry "id"), field "text" text])
      | _ => none
    return some (object "messages" (toJson prompts))
  | "get_entries" | "get_tree" =>
    let saved := (← rt.snapshot).saved
    let (key, entries) ← if cmd.kind == "get_tree" then pure ("tree", sessionTree saved.entries) else do
      let since : Option String ← cmd.readOptional "since"
      let start ← match since with
        | none => pure 0
        | some id => do
          let some index := saved.entries.findIdx? (fun entry => str entry "id" == id) |
            throw (IO.userError s!"Entry not found: {id}")
          pure (index + 1)
      pure ("entries", saved.entries.extract start saved.entries.size)
    return some (Json.mkObj [field key entries, field "leafId" saved.leaf])
  | "set_session_name" =>
    let name : String ← cmd.require "name"
    let name := name.trimAscii.toString
    if name.isEmpty then throw (IO.userError "Session name cannot be empty")
    rt.live.atomically do
      let live ← get
      let saved ← Session.append live.saved (typed "session_info" [field "name" name])
      set { live with saved }
    rt.emit (typed "session_info_changed" [field "name" name])
    return none
  | "new_session" | "switch_session" | "fork" | "clone" =>
    let before ← rt.snapshot
    let parent ← if cmd.kind == "new_session" then cmd.readOptional "parentSession" else pure none
    let switched ← if cmd.kind == "switch_session" then do
        let path ← Tools.absolutePath before.cwd (← cmd.require "sessionPath")
        let saved ← Session.load path
        let cwd ← Tools.absolutePath before.cwd (str saved.header "cwd")
        unless ← cwd.isDir do
          throw (IO.userError s!"Stored session working directory does not exist: {cwd}\nSession file: {path}\nCurrent working directory: {before.cwd}")
        pure (some (saved, cwd, path))
      else pure none
    let (leaf, selected) ← if ["fork", "clone"].contains cmd.kind then do
        let id ← if cmd.kind == "fork" then some <$> cmd.require "entryId" else pure none
        forkTarget before.saved id
      else pure (none, none)
    jobs.stopShells
    rt.queues.clear
    jobs.stop rt
    rt.flushPendingBash
    let live ← rt.snapshot
    let sessionDir ← rt.sessionDir.get
    if let some (saved, cwd, path) := switched then
      -- The outgoing session may have appended its last turn after validation.
      let saved ← if live.saved.path == some path then Session.load path else pure saved
      let saved := if rt.opts.persist then saved else { saved with path := none }
      let selection : AgentPrint.Args := { resourceTrust := rt.opts.resourceTrust }
      rt.reset (← remember (← loadLive selection rt.dir cwd rt.catalog saved))
        (path.parent.getD sessionDir) .resume
    else
      let dir := if rt.opts.persist then some sessionDir else none
      let saved ← if cmd.kind == "new_session" then Session.create live.cwd dir parent else do
        Session.fork (← IO.ofExcept (Session.branch live.saved leaf)) live.cwd dir
      let selection : AgentPrint.Args := {
        model := some live.model.fullId, thinking := some live.thinking, resourceTrust := rt.opts.resourceTrust }
      rt.reset (← remember (← loadLive selection rt.dir live.cwd rt.catalog saved)) sessionDir
        (if cmd.kind == "new_session" then .new else .fork)
    return some (Json.mkObj (field "cancelled" false :: optional "text" selected))
  | "compact" =>
    let focus := (← cmd.readOptional "customInstructions").getD ""
    jobs.stop rt
    rt.cancelled.set false
    if let .rejectedBusy ← rt.queues.apply (.compactBegin true) then
      throw (IO.userError "Agent is already processing.")
    let task ← IO.asTask (prio := .dedicated) do
      try
        let result ← rt.compact "manual" (some focus)
        cmd.respond rt result
      catch error =>
        cmd.respond rt (error := some error.toString)
      finally discard (rt.queues.apply .compactEnd)
    jobs.active.set (some task)
    return none
  | "bash" =>
    let command : String ← cmd.require "command"
    let exclude : Option Bool ← cmd.readOptional "excludeFromContext"
    let live ← rt.snapshot
    let cancel ← IO.mkRef false
    let task ← IO.asTask (prio := .dedicated) do
      try
        let result ← Tools.executeBash live.cwd command cancel.get (shellPath := live.settings.shellPath)
            (shellCommandPrefix := live.settings.shellCommandPrefix) fun delta =>
          rt.emit (typed "bash_execution_update" (field "delta" delta :: optional "id" cmd.id))
        rt.recordBash {
          command, output := result.output, exitCode := result.exitCode
          cancelled := result.cancelled, truncated := result.truncated, fullOutputPath := result.fullOutputPath
          excludeFromContext := exclude, timestamp := ← nowMs }
        cmd.respond rt (some (JsonMode.omitNullFields (toJson result)))
      catch error => cmd.respond rt (error := some error.toString)
    jobs.shells.modify (·.push (cancel, task))
    return none
  | "abort_bash" =>
    for (cancel, _) in ← jobs.shells.get do cancel.set true
    return none
  | "get_commands" =>
    let resources := (← rt.snapshot).resources
    let describe (kind name description : String) (path : FilePath) :=
      Json.mkObj [field "name" name, field "description" description, field "source" kind,
        field "sourceInfo" (resources.paths.sourceInfo[path]?.map Resources.SourceInfo.toJson |>.getD .null)]
    let templates := resources.templates.map fun t => describe "prompt" t.name t.description t.path
    let skills := resources.skills.map fun s => describe "skill" ("skill:" ++ s.name) s.description s.path
    let commands := (Extension.commandsFor rt.extensions).map fun cmd =>
      Json.mkObj [field "name" cmd.name, field "description" cmd.description, field "source" "extension"]
    return some (object "commands" (toJson (commands ++ templates ++ skills)))
  | _ => throw (IO.userError s!"Unknown command: {cmd.kind}")

@[extern "leanpi_rpc_read_stdin"] private opaque readStdin : Unit → IO (Option ByteArray)

def run (opts : AgentPrint.Args) (extensions : Array Extension := #[]) : IO UInt32 := Terminal.withSignals do
  if opts.text.any (·.startsWith "@") then throw (IO.userError "RPC mode does not support @file arguments")
  let rt ← Runtime.openSession opts (← JsonMode.output) extensions
  let jobs : Jobs := { active := ← IO.mkRef none, shells := ← IO.mkRef #[] }
  let process (bytes : ByteArray) : IO Unit := do
    let line := String.fromUTF8Lossy bytes
    let result := Compat.Json.parse line >>= Command.parse
    match result with
    | .error _ =>
      rt.emit (typed "response" [field "command" "parse", field "success" false,
        field "error" "Failed to parse command: expected a JSON object with a type and optional string id"])
    | .ok cmd =>
      if cmd.kind != "extension_ui_response" then
        try
          let result ← handle rt jobs cmd
          unless ["prompt", "compact", "bash"].contains cmd.kind && result.isNone do
            cmd.respond rt result
        catch error => cmd.respond rt (error := some error.toString)
    jobs.shells.set (← (← jobs.shells.get).filterM fun (_, task) => return !(← IO.hasFinished task))
  let mut pending := ByteArray.empty
  try
    while !(← Terminal.interrupted) do
      let some bytes ← readStdin () |
        if !pending.isEmpty then process pending
        break
      let mut start := 0
      for i in [:bytes.size] do
        if bytes[i]! == 10 then
          process (pending ++ bytes.extract start i)
          pending := ByteArray.empty
          start := i + 1
      pending := pending ++ bytes.extract start bytes.size
  finally
    rt.queues.clear
    try jobs.stop rt finally
      try jobs.stopShells finally rt.flushPendingBash
  Terminal.exitCode

end LeanPi.Rpc
