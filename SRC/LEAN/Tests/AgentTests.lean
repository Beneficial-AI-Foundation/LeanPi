import CODE.LeanPi.Prompt
import CODE.LeanPi.Session
import CODE.LeanPi.Rpc
import CODE.LeanPi.JsonMode
import CODE.LeanPi.Compat.Json

open Lean LeanPi System

private def check (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError s!"Test failed: {label}")

private def testPromptDiagnostic : IO Unit := do
  let attempted ← IO.mkRef false
  let stderr := { (← IO.getStderr) with putStr := fun _ => do
    attempted.set true
    throw (IO.userError "stderr unavailable") }
  IO.withStderr stderr <| LeanPi.Rpc.logPromptError (IO.userError "prompt failed")
  check "prompt failure survives a diagnostic write error" (← attempted.get)

#eval show IO Unit from do
  let events ← IO.mkRef (#[] : Array String)
  try
    Rpc.withDeferredQueueUpdate (events.modify (·.push "queue_update")) fun deferUpdate _ => do
      deferUpdate
      throw (IO.userError "preparing steering")
  catch _ => events.modify (·.push "agent_settled")
  check "steering preparation failure reports the dequeue before settlement"
    ((← events.get) == #["queue_update", "agent_settled"])

#eval show IO Unit from do
  let result ← (Rpc.withDeferredQueueUpdate (throw (IO.userError "queue write failed")) fun deferUpdate _ => do
    deferUpdate
    throw (IO.userError "preparing steering")).toBaseIO
  check "a failed queue update preserves the steering preparation error"
    (match result with | .error (.userError message) => message == "preparing steering" | _ => false)

private def call (name : String) (args : List (String × Json)) : ToolCall :=
  { id := "fixture-" ++ name, name, arguments := Json.mkObj args }

/-- A permit for `call` from `Guard.authorizeCall` with no guards, as the agent gives one. -/
private def permit (call : ToolCall) : IO (Guard.Permit call) := do
  match ← Guard.authorizeCall call false true (pure false) [] with
  | .ok permit => pure permit
  | .error _ => throw (IO.userError s!"Test failed: no permit for {call.name}")

private def blockTexts (messages : Array Message) : Array String :=
  messages.filterMap fun
    | .user msg => some msg.content.textValue
    | .toolResult msg => some (ContentBlock.texts msg.content)
    | _ => none

private def testAgent (cwd : FilePath) : IO Unit := do
  IO.FS.writeFile (cwd / "demo.txt") "before\n"
  let read := call "read" [("path", toJson "demo.txt")]
  let edit := call "edit" [
    ("path", toJson "demo.txt"), ("edits", toJson #[Json.mkObj [("oldText", toJson "before"), ("newText", toJson "after")]])]
  let bash := call "bash" [("command", toJson "cat demo.txt")]
  let inputs ← IO.mkRef (#[] : Array (Array String))
  let queues ← Agent.Queues.create
  let streamed ← IO.mkRef ""
  let provider : Provider := {
    stream := fun _ _ _ => throw (IO.userError "Expected conversation context")
    streamContext := some fun request emit _ => do
      let turn := (← inputs.get).size
      inputs.modify (·.push (blockTexts request.messages))
      let toolCalls := if turn == 0 then #[read, edit] else if turn == 1 then #[bash] else #[]
      if turn == 0 then
        queues.steer "first steering"
        queues.steer "second steering"
        queues.followUp "follow-up"
      emit (.done {
        content := if toolCalls.isEmpty then Tools.text "all done" else toolCalls.map .toolCall
        api := "fixture", provider := "fixture", model := "fixture", timestamp := ← nowMs
        stopReason := if toolCalls.isEmpty then .stop else .toolUse }) }
  let interrupted : Array Message := #[
    .user { content := .text "prior turn", timestamp := 1 },
    .assistant {
      api := "fixture"
      provider := "fixture"
      model := "fixture"
      timestamp := 2
      content := #[.toolCall { read with id := "prior-read" }]
      stopReason := .toolUse }]
  let result ← Agent.run {
    provider, cwd
    request := {
      model := "fixture"
      systemPrompt := "fixture"
      messages := interrupted
      tools := Tools.defaultNames.filterMap Tools.declaration } } queues "start" (fun event => do
        if let .toolExecutionUpdate _ delta := event then streamed.modify (· ++ delta))
  check "agent ends after follow-up" (ContentBlock.texts result.content == "all done")
  let inputs ← inputs.get
  check "resume supplies missing prior tool results" (inputs[0]?.map (·.extract 0 2) == some #["prior turn", "No result provided"])
  let inputs := inputs.map (fun turn => turn.extract 2 turn.size)
  check "steering follows complete tool batch, follow-up waits for stop" (inputs == #[
    #["start"],
    #["start", "before\n", "Successfully replaced 1 block(s) in demo.txt.", "first steering"],
    #["start", "before\n", "Successfully replaced 1 block(s) in demo.txt.", "first steering", "after\n", "second steering"],
    #["start", "before\n", "Successfully replaced 1 block(s) in demo.txt.", "first steering", "after\n", "second steering", "follow-up"]])
  check "bash update streamed" ((← streamed.get) == "after\n")
  IO.println "Scripted agent read, edit, bash, steering, and follow-up passed"

private def testTools (cwd : FilePath) : IO Unit := do
  let write := call "write" [("path", toJson "sub/note.txt"), ("content", toJson "one\ntwo\nthree\n")]
  let (written, failed) ← Tools.run cwd write (← permit write) (pure false) (fun _ => pure ())
  check "write creates parent and reports path" (!failed && ContentBlock.texts written == "Successfully wrote to sub/note.txt")
  let read := call "read" [("path", toJson "sub/note.txt"), ("offset", toJson (2 : Nat)), ("limit", toJson (1 : Nat))]
  let (data, _) ← Tools.run cwd read (← permit read) (pure false) (fun _ => pure ())
  check "read range notice" (ContentBlock.texts data == "two\n\n[2 more lines in file. Use offset=3 to continue.]")
  let wide := String.ofList (List.replicate (Tools.maxBytes + 1) 'x')
  IO.FS.writeFile (cwd / "wide.txt") (wide ++ "\nlast")
  let readWide := call "read" [("path", toJson "wide.txt")]
  let (limited, _) ← Tools.run cwd readWide (← permit readWide) (pure false) (fun _ => pure ())
  check "read rejects first overlong line with continuation advice"
    ((ContentBlock.texts limited).startsWith "[Line 1 is 50.0KB, exceeds 50.0KB limit.")
  IO.FS.writeFile (cwd / "many.txt") (String.join (List.replicate 2001 "line\n"))
  let readMany := call "read" [("path", toJson "many.txt")]
  let (limited, _) ← Tools.run cwd readMany (← permit readMany) (pure false) (fun _ => pure ())
  check "read truncates at 2000 lines"
    ((ContentBlock.texts limited).endsWith "[Showing lines 1-2000 of 2002. Use offset=2001 to continue.]")
  let tail := call "bash" [("command", toJson "cat wide.txt")]
  let (output, failed) ← Tools.run cwd tail (← permit tail) (pure false) (fun _ => pure ())
  let output := ContentBlock.texts output
  check "bash drops an incomplete first line at the byte cap"
    (!failed && output.startsWith "last\n\n[Showing lines 2-2 of 2 (50.0KB limit). Full output: ")
  if let some path := (output.splitOn "Full output: ")[1]? then
    let path := FilePath.mk (path.dropEnd 1).toString
    check "bash retains full temp output" ((← IO.FS.readFile path) == wide ++ "\nlast")
    IO.FS.removeFile path
  let mixed := cwd / "mixed.txt"
  IO.FS.writeFile mixed "first\r\nsecond\nthird\r\n"
  let edit := call "edit" [("path", toJson "mixed.txt"), ("edits", toJson #[Json.mkObj [
    ("oldText", toJson "second"), ("newText", toJson "two\nand a half")]])]
  let _ ← Tools.run cwd edit (← permit edit) (pure false) (fun _ => pure ())
  check "edit preserves mixed line endings" ((← IO.FS.readFile mixed) == "first\r\ntwo\nand a half\nthird\r\n")
  let bash := call "bash" [("command", toJson "printf ready; sleep 3"), ("timeout", toJson (0.2 : Float))]
  let began ← IO.monoMsNow
  let gotOutputAt ← IO.mkRef 0
  let (output, failed) ← Tools.run cwd bash (← permit bash) (pure false) (fun _ => do gotOutputAt.set (← IO.monoMsNow))
  check "bash timeout terminates process group quickly" ((← IO.monoMsNow) - began < 1500)
  check "bash emits data before timeout" ((← gotOutputAt.get) > 0 && (← gotOutputAt.get) - began < 200)
  check "bash timeout text" (failed && ContentBlock.texts output == "ready\n\nCommand timed out after 0.2 seconds")
  let abort := call "bash" [("command", toJson "printf ready; sleep 3")]
  let cancelled ← IO.mkRef false
  let (output, failed) ← Tools.run cwd abort (← permit abort) cancelled.get (fun _ => cancelled.set true)
  check "bash abort text" (failed && ContentBlock.texts output == "ready\n\nCommand aborted")
  IO.println "Tool write, read ranges and caps, mixed-EOL edit, live bash output, truncation, timeout, and abort passed"

/-- A guard that throws blocks the call, and an abort during a guard stops it, as in Pi. -/
private def testGuards (cwd : FilePath) : IO Unit := do
  let ran ← IO.mkRef false
  let hooked ← IO.mkRef false
  let cancelled ← IO.mkRef false
  let results ← IO.mkRef (#[] : Array ToolResultMessage)
  let guarded := call "fixture_guarded" []
  let tool : Extension.Tool := {
    declaration := {
      name := "fixture_guarded"
      description := "Record that the tool ran"
      parameters := Json.mkObj [("type", toJson "object")] }
    run := fun _ _ _ _ _ _ _ => do
      ran.set true
      pure (Tools.text "guarded tool ran", false) }
  let runWith (guard : ToolCall → IO (Option String)) : IO (Array ToolResultMessage) := do
    ran.set false
    hooked.set false
    cancelled.set false
    results.set #[]
    let provider : Provider := {
      stream := fun _ _ _ => throw (IO.userError "Expected conversation context")
      streamContext := some fun request emit _ => do
        let first := !request.messages.any fun | .toolResult _ => true | _ => false
        emit (.done {
          content := if first then #[.toolCall guarded] else Tools.text "done"
          api := "fixture", provider := "fixture", model := "fixture", timestamp := ← nowMs
          stopReason := if first then .toolUse else .stop }) }
    let extension : Extension := {
      name := "guard fixture"
      tools := #[tool]
      toolCall := guard
      toolResult := fun _ _ => do
        hooked.set true
        pure none }
    discard <| Agent.run {
      provider, cwd
      extensions := #[extension]
      cancelled := cancelled.get
      request := { model := "fixture", systemPrompt := "fixture", messages := #[], tools := #[] } }
      (← Agent.Queues.create) "start" fun
        | .toolExecutionEnd _ result => results.modify (·.push result)
        | _ => pure ()
    results.get
  let blocked ← runWith fun _ => throw (IO.userError "guard fixture error")
  check "throwing guard blocks the tool" (!(← ran.get) && blocked.size == 1 &&
    blocked.all (·.isError) && blocked.all fun result =>
      ContentBlock.texts result.content == "Extension guard fixture tool_call failed: guard fixture error")
  check "blocked call skips tool_result hooks" (!(← hooked.get))
  let aborted ← runWith fun _ => do
    cancelled.set true
    pure none
  check "abort during a guard stops the tool" (!(← ran.get) && aborted.size == 1 &&
    aborted.all (·.isError) && aborted.all (ContentBlock.texts ·.content == "Operation aborted"))
  check "abort after the guards still runs tool_result hooks" (← hooked.get)
  -- A permit names its call, so a runner refuses a permitted call of another tool.
  let target := cwd / "permit-for-read.txt"
  let readCall := call "read" [("path", toJson target.toString), ("content", toJson "x")]
  let readPermit ← permit readCall
  let wrote ← try
      discard <| Tools.write cwd readCall readPermit (pure false)
      pure true
    catch _ => pure false
  check "write refuses a permit for a read call" (!wrote && !(← target.pathExists))
  ran.set false
  let invoked ← try
      discard <| tool.invoke cwd readCall readPermit (pure false) (fun _ => pure ()) none none
      pure true
    catch _ => pure false
  check "an extension tool refuses a permit for another tool's call" (!invoked && !(← ran.get))
  IO.println "Throwing guard, abort during a guard, and permits for another tool passed"

private def testSession : IO Unit := do
  let some bin := (← IO.appPath).parent | throw (IO.userError "Test executable has no parent directory")
  let fixture ← Session.load (bin / ".." / ".." / ".." / "testdata" / "session-v3.jsonl")
  let roundTrip ← IO.ofExcept (Session.parse (Session.serialize fixture))
  check "v3 round trip preserves raw entries" (roundTrip.header == fixture.header && roundTrip.entries == fixture.entries)
  check "v3 model selection" (Session.selectedModel fixture == some ("openai-codex", "gpt-6.1-sol"))
  check "active branch applies context edit" (blockTexts (← IO.ofExcept (Session.messages fixture)) == #["New branch"])
  let old ← IO.ofExcept (Session.branch fixture (some "b2c3d4e5"))
  let messages ← IO.ofExcept (Session.messages old)
  check "branch excludes other subtree" (messages.size == 3 && blockTexts messages == #["Hello"])
  let appended ← Session.appendMessage { old with path := none } (.user { content := .text "next", timestamp := 123 })
  check "append uses selected branch parent" ((appended.entries.back!.getObjValAs? String "parentId").toOption == some "b2c3d4e5")
  IO.FS.withTempDir fun dir => do
    let path := dir / "no-newline.jsonl"
    IO.FS.writeFile path (Session.serialize fixture).trimAsciiEnd.toString
    let loaded ← Session.load path
    let _ ← Session.appendMessage loaded (.user { content := .text "appended", timestamp := 123 })
    check "append repairs a missing final line terminator" ((← Session.load path).entries.size == fixture.entries.size + 1)
  IO.println "Pi v3 session fixture round trip, context edit, model, and branch passed"

private def newMessage (content : String := "test") : Message :=
  .user { content := .text content, timestamp := 123 }

private def ioError (action : IO α) : IO String := do
  try
    let _ ← action
    return ""
  catch error => return error.toString

private def sessionSafety (cwd : FilePath) : IO Unit := do
  let dir := cwd / "sessions"
  let pending ← Session.create cwd (some dir)
  let path := pending.path.get!
  let pending ← Session.append pending (Json.mkObj [("type", toJson "session_info"), ("name", toJson "pending")])
  check "S11 deferred setup and exclusive creation" (!(← path.pathExists))
  IO.FS.createDirAll dir
  IO.FS.writeFile path "keep"
  check "S11 deferred setup and exclusive creation" (!(← ioError (Session.appendMessage pending newMessage)).isEmpty &&
    (← IO.FS.readFile path) == "keep")
  let _ ← Session.appendMessage (← Session.create cwd (some dir)) (newMessage "older")
  let newer := dir / "partial.jsonl"
  IO.sleep 20
  IO.FS.writeFile newer (pending.header.compress ++ "\n{\"type\":\n{}\n")
  let error ← ioError (Session.latest dir cwd)
  check "S10 continue uses header and imports legacy" (error.contains newer.toString)
  for version in [1, 2] do
    IO.sleep 20
    let legacy := pending.header.setObjVal! "version" (toJson version)
    let msg := Json.mkObj [("type", toJson "message"), ("message", toJson (newMessage "legacy")),
      ("timestamp", pending.header.getObjVal? "timestamp" |>.toOption.getD .null)]
    let msg := if version == 1 then msg else (msg.setObjVal! "id" (toJson "v2-message")).setObjVal! "parentId" .null
    let raw := legacy.compress ++ "\n" ++ msg.compress ++ "\n"
    IO.FS.writeFile newer raw
    let some loaded ← Session.latest dir cwd | throw (IO.userError "Expected a legacy session")
    let imported ← Session.appendMessage loaded (newMessage "after import")
    check "S10 continue uses header and imports legacy" (imported.path != some newer &&
      (← IO.FS.readFile newer) == raw &&
      blockTexts (← IO.ofExcept (Session.messages (← Session.load imported.path.get!))) == #["legacy", "after import"])
  let transcript ← Session.appendMessage (← Session.create cwd (some dir)) (newMessage "prior")
  let partialPath := transcript.path.get!
  let damaged := (Session.serialize transcript).toUTF8 ++ "{\"type\":".toUTF8.push 0xf0
  IO.FS.writeBinFile partialPath damaged
  let recovered ← Session.load partialPath
  check "compat reload skips a malformed final JSONL record"
    (blockTexts (← IO.ofExcept (Session.messages recovered)) == #["prior"])
  let recovered ← Session.appendMessage recovered (newMessage "after recovery")
  check "compat continuation preserves the damaged source and publishes a valid transcript"
    (recovered.path != transcript.path && (← IO.FS.readBinFile partialPath).data == damaged.data &&
      blockTexts (← IO.ofExcept (Session.messages (← Session.load recovered.path.get!))) == #["prior", "after recovery"])
  let saved ← Session.appendMessage (← Session.create cwd (some dir)) (newMessage "original")
  let path := saved.path.get!
  let moved := cwd / "moved.jsonl"
  IO.FS.rename path moved
  check "S12 moved and replaced session conflicts" ((← ioError (Session.appendMessage saved newMessage)).contains "Session changed or moved" &&
    !(← path.pathExists))
  let original ← IO.FS.readFile moved
  IO.FS.writeFile path original
  check "S12 moved and replaced session conflicts" ((← ioError (Session.appendMessage saved newMessage)).contains "Session changed or moved" &&
    (← IO.FS.readFile path) == original)
  let loaded ← Session.load path
  IO.FS.writeFile path (original.replace "\"type\":\"session\"" "\"type\":\"foreign\"")
  check "S12 moved and replaced session conflicts" ((← ioError (Session.appendMessage loaded newMessage)).contains "Session changed or moved")
  let modelChange ← Session.append (← Session.create cwd) (Json.mkObj [("type", toJson "model_change"),
    ("provider", toJson "openai"), ("modelId", toJson "private")])
  let assistant : AssistantMessage := {
    api := "anthropic-messages", provider := "anthropic", model := "branch-model",
    content := Tools.text "branch reply", timestamp := 1, stopReason := .stop }
  let reply ← Session.appendMessage modelChange (.assistant assistant)
  let branch ← IO.ofExcept (Session.branch reply modelChange.leaf)
  check "S17 active assistant restores the model" (Session.selectedModel reply == some ("anthropic", "branch-model") &&
    Session.selectedModel branch == some ("openai", "private"))
  IO.println "S10, S11, S12, S17 session regressions passed"

private def editConflict (cwd : FilePath) : IO Unit := do
  let path := cwd / "edit-conflict"
  let edit := call "edit" [("path", toJson "edit-conflict"), ("oldText", toJson "old"), ("newText", toJson "ours")]
  let before := "old\noriginal\n"
  let concurrent := "old\nfrom the editor\n"
  for replaceInode in [false, true] do
    IO.FS.writeFile path before
    let checks ← IO.mkRef 0
    let changed ← IO.mkRef false
    let cancelled : BaseIO Bool := do
      checks.modify (· + 1)
      if (← checks.get) == 2 then
        let result ← EIO.toBaseIO do
          if replaceInode then IO.FS.rename path (cwd / "old-inode")
          IO.FS.writeFile path concurrent
        changed.set result.isOk
      return false
    let error ← ioError (Tools.edit cwd edit (← permit edit) cancelled)
    check "S2 edit detects content and inode changes" (error.contains "File changed" && (← changed.get) &&
      (← IO.FS.readFile path) == concurrent)
  IO.println "S2 edit conflict regression passed"

private def deferFixtureStatus (name : String) (ctx : Extension.CommandContext) : IO Unit := do
  let some root ← IO.getEnv "LEANPI_STATUS_FIXTURE_DIR" |
    throw (IO.userError "Missing status fixture directory")
  let dir := FilePath.mk root / name
  let awaitFile (name : String) : IO Unit := do
    for _ in [:500] do
      if ← (dir / name).pathExists then return
      IO.sleep 20
    throw (IO.userError ("Missing status fixture signal " ++ name))
  let _ ← IO.asTask (prio := .dedicated) do
    awaitFile "publish"
    ctx.setStatus "example-status" (some ("Deferred fixture " ++ name))
    IO.FS.writeFile (dir / "published") ""
    awaitFile "clear"
    ctx.setStatus "example-status" none
    IO.FS.writeFile (dir / "cleared") ""

private def extensionFixture : Extension := {
  name := "test extension"
  tools := #[{
    declaration := {
      name := "fixture_echo"
      description := "Echo from the extension"
      parameters := Json.mkObj [("type", toJson "object")] }
    run := fun _ _ _ _ _ _ _ => pure (Tools.text "extension tool ran", false) }]
  commands := #[{
    name := "example", description := "Show a message or submit a fixture prompt"
    run := fun args ctx => do
      ctx.showMessage ("Extension received " ++ args)
      if args == "notice" || args == "clear" then
        for (key, value) in [
            ("example-status", "Example status · "), ("example-secondary", "Secondary fixture"),
            ("example-notice", "[Powerline fixture notice]")] do
          ctx.setStatus key (if args == "notice" then some value else none)
      else if let ["background", name] := args.splitOn " " then deferFixtureStatus name ctx
      else ctx.submitPrompt ("raw " ++ args) }]
  sessionStart := fun event => do
    if let some path ← IO.getEnv "LEANPI_EXTENSION_TRACE" then
      IO.FS.withFile path .append fun file => file.putStrLn
        (match event.reason with
        | .startup => "startup" | .reload => "reload" | .new => "new" | .resume => "resume" | .fork => "fork")
  input := pure ∘ (·.replace "raw " "extension ")
  toolCall := fun call => pure (if (call.arguments.getObjValAs? Bool "block").toOption == some true then
    some "blocked by extension" else none)
  toolResult := fun _ result => pure (some (result.content ++ Tools.text "after extension tool", result.isError))
  agentEnd := fun messages => do
    check "agentEnd receives run messages" (messages.any fun | .assistant _ => true | _ => false)
    if let some path ← IO.getEnv "LEANPI_EXTENSION_TRACE" then
      IO.FS.withFile path .append fun file => file.putStrLn "agent_end"
}

private def throwingExtension (mode : String) : Extension := {
  name := "throwing fixture"
  sessionStart := fun event => do
    if mode == "switch" && event.reason == .resume then throw (IO.userError "resume fixture error")
  input := fun text =>
    if mode == "agent" then throw (IO.userError "input fixture error") else pure text
  toolCall := fun _ =>
    if mode == "guard" then throw (IO.userError "tool call fixture error") else pure none
  toolResult := fun _ _ =>
    if mode == "agent" then throw (IO.userError "tool result fixture error") else pure none
  agentEnd := fun _ => do
    if mode == "agent" then throw (IO.userError "agent end fixture error")
}

private def runExtension (args : List String) : IO Unit := do
  let opts ← IO.ofExcept (AgentPrint.arguments args {})
  let extensions := #[extensionFixture]
  let failure ← IO.getEnv "LEANPI_THROWING_EXTENSION"
  let extensions := if let some mode := failure then
    extensions.push (throwingExtension mode) else extensions
  let code ← match opts.mode with
    | "text" => AgentPrint.run opts extensions
    | "json" => JsonMode.run opts extensions
    | "rpc" => Rpc.run opts extensions
    | _ => Interactive.run (← Interactive.providerAgent opts extensions)
  check "extension fixture exits successfully" (code == 0)

def main : List String → IO Unit
  | "extension" :: args => runExtension args
  | ["create-session-safety", destination, payload] => do
    let _ ← FileIO.createSession destination (← IO.FS.readBinFile ⟨payload⟩)
    pure ()
  | ["write-failure-safety", path] => do
    let data := (String.ofList (List.replicate 4096 'a')).toUTF8
    for _ in [:128] do
      let error ← ioError (FileIO.writeInPlace path data none)
      check "S21 failed writes release their descriptor" (error.contains "File too large")
    FileIO.writeInPlace path "closed".toUTF8 none
  | ["tool", cwd, name, args] => do
    let call : ToolCall := { id := "data-safety", name, arguments := ← IO.ofExcept (Compat.Json.parse args) }
    let (output, failed) ← Tools.run ⟨cwd⟩ call (← permit call) (pure false) (fun _ => pure ())
    if failed then throw (IO.userError (ContentBlock.texts output))
    IO.println (ContentBlock.texts output)
  | ["append-safety", path, count] => do
    let mut saved ← Session.load ⟨path⟩
    let wide := String.ofList (List.replicate 262144 'x')
    for i in [:count.toNat!] do
      saved ← Session.appendMessage saved (newMessage (s!"lean-{i}:" ++ wide))
  | ["parse", path] => do
    let saved ← Session.load ⟨path⟩
    let messages ← IO.ofExcept (Session.messages saved)
    check "persisted tool replies parse back" ((messages.filter (fun | .toolResult _ => true | _ => false)).size == 3)
    IO.println s!"Parsed persisted v3 session with {messages.size} messages and three tool results"
  | [] => do
    testPromptDiagnostic
    testSession
    IO.FS.withTempDir fun dir => do
      testAgent dir
      testTools dir
      testGuards dir
      editConflict dir
      sessionSafety dir
  | _ => throw (IO.userError "Unknown agent test mode")
