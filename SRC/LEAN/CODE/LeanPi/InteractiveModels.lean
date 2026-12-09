import CODE.LeanPi.InteractiveCatalog
import CODE.LeanPi.Settings
import CODE.LeanPi.Providers.OpenAICodex
import CODE.LeanPi.Providers.Anthropic
import CODE.LeanPi.Providers.OpenAIChat
import CODE.LeanPi.Compat.Json

namespace LeanPi.Interactive
open Lean System Provider.Http

def Model.transport (model : Model) : Option Provider :=
  let codex := OAuth.isProvider model.provider
  if model.baseUrl.isNone && !codex && !["openai", "anthropic"].contains model.provider then none
  else match model.api with
  | "openai-codex-responses" => if codex then some OpenAICodex.provider else none
  | "openai-responses" => some OpenAICodex.responsesProvider
  | "openai-completions" => some OpenAIChat.provider
  | "anthropic-messages" => some Anthropic.provider
  | _ => none

def fallbackModel (provider id : String) : Model :=
  { provider, id
    api := match provider with
      | "openai-codex" => "openai-codex-responses"
      | "openai" => "openai-completions"
      | "anthropic" => "anthropic-messages"
      | _ => ""
    reasoning := provider == "openai-codex"
    thinkingMap := if provider == "openai-codex" then #[("off", some "none"), ("minimal", some "low")] else #[] }

private def objectFields (value : Json) : List (String × Json) :=
  (value.getObj?.toOption.map (·.toList)).getD []

private def jsonField [FromJson α] (value : Json) (key : String) (fallback : α) : α :=
  (value.getObjValAs? α key).toOption.getD fallback

private def mergeRates (base : Cost) (value : Json) : Cost :=
  { input := jsonField value "input" base.input, output := jsonField value "output" base.output
    cacheRead := jsonField value "cacheRead" base.cacheRead, cacheWrite := jsonField value "cacheWrite" base.cacheWrite }

private def overlay (model : Model) (value : Json) : Model :=
  let cost := get value "cost"
  let headers := (objectFields (get value "headers")).filterMap fun (k, v) => v.getStr?.toOption.map (k, ·)
  let thinking := (objectFields (get value "thinkingLevelMap")).filterMap fun (k, v) =>
    if v.isNull then some (k, none) else v.getStr?.toOption.map fun s => (k, some s)
  { model with
    name := jsonField value "name" model.name
    api := jsonField value "api" model.api
    baseUrl := (value.getObjValAs? String "baseUrl").toOption.or model.baseUrl
    key := (value.getObjValAs? String "apiKey").toOption.or model.key
    headers := model.headers.filter (fun (k, _) => !headers.any (·.1.toLower == k.toLower)) ++ headers.toArray
    contextWindow := jsonField value "contextWindow" model.contextWindow
    maxTokens := jsonField value "maxTokens" model.maxTokens
    reasoning := jsonField value "reasoning" model.reasoning
    input := jsonField value "input" model.input
    compat := (value.getObjVal? "compat").toOption.or model.compat
    adaptiveThinking := jsonField (get value "compat") "forceAdaptiveThinking" model.adaptiveThinking
    thinkingMap := model.thinkingMap.filter (fun (k, _) => !thinking.any (·.1 == k)) ++ thinking.toArray
    rates := if cost.isNull then model.rates else some (mergeRates (model.rates.getD {}) cost)
    tiers := if (get cost "tiers").isNull then model.tiers else
      (array cost "tiers").map fun tier => (nat tier "inputTokensAbove", mergeRates {} tier) }

structure ModelCatalog where
  models : Array Model := builtins
  private providers : Json := .null

private def ModelCatalog.fallback (catalog : ModelCatalog) (provider id : String) : Model :=
  let config := get catalog.providers provider
  overlay (overlay (fallbackModel provider id) config) (get (get config "modelOverrides") id)

private def readOptionalCatalog (path : FilePath) : IO Json := do
  try
    let some content ← Settings.readOptional path | return .null
    return (Compat.Json.parse content).toOption.getD .null
  catch _ => return .null

private def extraCodexIndices (dir : FilePath) : IO (Array Nat) := do
  let config ← readOptionalCatalog (dir / "multi-pass.json")
  let subscriptions := (array config "subscriptions").filter (fun entry => str entry "provider" == OAuth.providerId)
  let mut indices := subscriptions.map (fun entry => nat entry "index")
  let env := (← IO.getEnv "MULTI_SUB").getD ""
  let count := (env.splitOn ",").foldl (init := 0) fun count part =>
    match part.trimAscii.toString.splitOn ":" with
    | provider :: fields =>
      if provider != OAuth.providerId then count else
      let value := fields.headD ""
      let value := if value.isEmpty then "1" else value.trimAscii.toString
      let value := if value.startsWith "+" then (value.drop 1).toString else value
      count + ((value.takeWhile Char.isDigit).toString.toNat?).getD 0
    | [] => count
  let mut next := 2
  -- Pi adds the environment slots before assigning indices to unnumbered file entries.
  for _ in [indices.size:count] do
    while indices.contains next do next := next + 1
    indices := indices.push next
  let mut result := #[]
  for index in indices do
    if index >= 2 then
      unless result.contains index do result := result.push index
    else if index == 0 then
      while indices.contains next do next := next + 1
      result := result.push next
      next := next + 1
  return result

private def codexAccountModels (dir : FilePath) : IO (Array Model) := do
  let indices ← extraCodexIndices dir
  if indices.isEmpty then return #[]
  let cached ← readOptionalCatalog (dir / "models-store.json")
  let mut models := builtins.filter (·.provider == OAuth.providerId)
  for entry in array (get cached OAuth.providerId) "models" do
    let id := str entry "id"
    if ["gpt-6.2-astra", "gpt-6.2-sol"].contains id && !models.any (·.id == id) then
      let base := fallbackModel OAuth.providerId id
      let model := overlay base entry
      models := models.push { model with api := base.api, baseUrl := base.baseUrl, key := none }
  return indices.flatMap fun index =>
    models.map fun model =>
      { model with provider := s!"{OAuth.providerId}-{index}", name := s!"{model.name} (#{index})" }

def loadModels (dir : FilePath) : IO ModelCatalog := do
  let mut models := builtins ++ (← codexAccountModels dir)
  let some content ← Settings.readOptional (dir / "models.json") | return { models }
  let .ok data := Compat.Json.parse content | throw (IO.userError "Invalid models.json")
  for (name, value) in objectFields (get data "providers") do
    let overrides := get value "modelOverrides"
    models := models.map fun model => if model.provider != name then model
      else overlay (overlay model value) (get overrides model.id)
    for entry in array value "models" do
      let id := str entry "id"
      unless id.isEmpty do
        let base := overlay { fallbackModel name id with input := #["text"] } value
        let model := overlay base entry
        models := (models.filter (·.fullId != model.fullId)).push model
  return { models, providers := get data "providers" }

def Model.available (model : Model) : IO Bool := do
  if model.transport.isNone then return false
  let mock := (← IO.getEnv "LEANPI_TEST_PORT").isSome
  if mock && model.api != "openai-codex-responses" then return true
  let provider ← if mock && model.provider == OAuth.providerId && (← OAuth.testPort).isNone then
    pure "leanpi-test" else pure model.provider
  let saved ← Auth.read provider
  if model.api == "openai-codex-responses" then
    return match saved with
      | some (.oauth _) | some (.apiKey (some _)) => true
      | _ => false
  if let some (.apiKey (some key)) := saved then
    unless key.isEmpty do return true
  if let some value := model.key then
    if (← Auth.resolveConfigValue value).any (! ·.isEmpty) then return true
  let env := match model.provider with
    | "openai" => "OPENAI_API_KEY"
    | "anthropic" => "ANTHROPIC_API_KEY"
    | _ => ""
  return !env.isEmpty && (← IO.getEnv env).any (! ·.isEmpty)

private def defaultModelId (provider : String) : String :=
  if OAuth.isProvider provider then "gpt-6.1-sol" else match provider with
  | "anthropic" => Anthropic.defaultModel
  | "openai" => OpenAIChat.defaultModel
  | _ => ""

private def modelRef (value : String) : String × String :=
  match value.splitOn "/" with
  | provider :: id :: rest => (provider, String.intercalate "/" (id :: rest))
  | _ => ("", value)

private def resolveModel (explicitProvider explicitModel : Option String) (settings : Settings.Config)
    (catalog : ModelCatalog) (saved : Option (String × String)) : IO Model := do
  if explicitModel == some "" then throw (IO.userError "Specify a non-empty model ID")
  let explicit := (explicitModel.map modelRef).filter (! ·.2.isEmpty)
  let provider := explicitProvider.or ((explicit.map Prod.fst).filter (! ·.isEmpty))
  let provider := provider.or ((saved.map Prod.fst).or settings.defaultProvider)
  let configured := settings.defaultModel.filter (fun _ => settings.defaultProvider.all (fun name => provider == some name))
  let id := (explicit.map Prod.snd).or (((saved.filter fun (name, _) => provider == some name).map Prod.snd).or configured)
  let find (name id : String) := catalog.models.find? (fun model => model.provider == name && model.id == id)
  if let some name := provider then
    if name.isEmpty then throw (IO.userError "Specify a non-empty provider")
    if let some id := id then
      if let some model := find name id then return model
      let fallback := catalog.fallback name id
      if fallback.transport.isSome then return fallback
      throw (IO.userError s!"Unknown model {name}/{id}")
    if let some model := (find name (defaultModelId name)).or (catalog.models.find? (·.provider == name)) then return model
    throw (IO.userError s!"Unknown provider {name}")
  if let some id := id then
    let candidates := catalog.models.filter (fun model => model.id == id || model.name.toLower == id.toLower)
    for model in candidates do
      if ← model.available then return model
    if let some model := candidates[0]? then return model
    return catalog.fallback "openai-codex" id
  for name in ["openai-codex", "anthropic", "openai"] do
    if let some model := find name (defaultModelId name) then
      if ← model.available then return model
  for model in catalog.models do
    if ← model.available then return model
  return (find "openai-codex" (defaultModelId "openai-codex")).getD
    (catalog.fallback "openai-codex" (defaultModelId "openai-codex"))

def chooseModel (explicitProvider explicitModel : Option String) (settings : Settings.Config)
    (catalog : ModelCatalog) (saved : Option (String × String)) : IO Model := do
  let model ← resolveModel explicitProvider explicitModel settings catalog saved
  unless model.transport.isSome do throw (IO.userError s!"Unsupported model API for {model.fullId}: {model.api}")
  return model

def thinkingLevels : Array String := #["off", "minimal", "low", "medium", "high", "xhigh", "max"]

def Model.levels (model : Model) : Array String :=
  if !model.reasoning then #["off"]
  else thinkingLevels.filter fun level =>
    match (model.thinkingMap.find? (·.1 == level)).map Prod.snd with
    | some mapped => mapped.isSome
    | none => level != "xhigh" && level != "max"

def Model.clamp (model : Model) (level : String) : String := Id.run do
  let available := model.levels
  let some rank := thinkingLevels.findIdx? (· == level) | return available[0]?.getD "off"
  return (available.find? fun value => (thinkingLevels.findIdx? (· == value)).getD 0 >= rank)
    |>.getD (available.back?.getD "off")

def Model.request (model : Model) (level systemPrompt : String) (messages : Array Message)
    (tools : Array ToolDeclaration := #[]) : IO ModelRequest := do
  let key ← model.key.bindM Auth.resolveConfigValue
  let mut headers := #[]
  for (name, value) in model.headers do
    if let some resolved ← Auth.resolveConfigValue value then headers := headers.push (name, resolved)
  let thinking := if !model.reasoning then none else
    match model.thinkingMap.find? (·.1 == level) with
    | some (_, mapped) => mapped
    | none => if level == "off" then
        if ["openai-codex-responses", "openai-responses"].contains model.api then some "none" else none
      else some (if level == "minimal" && model.api == "openai-codex-responses" then "low" else level)
  return {
    model := model.id, systemPrompt, messages, tools, thinking, headers
    adaptiveThinking := model.adaptiveThinking, maxTokens := some model.maxTokens
    providerName := some model.provider, baseUrl := model.baseUrl, apiKey := key }

def Model.cost (model : Model) (usage : Usage) : Usage :=
  let input := usage.input + usage.cacheRead + usage.cacheWrite
  let rates := model.tiers.foldl (fun best tier =>
    if input > tier.1 && tier.1 >= best.1 then (tier.1, some tier.2) else best) (0, model.rates)
  match rates.2 with
  | none => usage
  | some rates =>
    let estimate (count : Nat) (rate : Float) := count.toFloat * rate / 1000000
    let input := estimate usage.input rates.input
    let output := estimate usage.output rates.output
    let cacheRead := estimate usage.cacheRead rates.cacheRead
    let longWrite := usage.cacheWrite1h.getD 0
    let cacheWrite := estimate (usage.cacheWrite - longWrite) rates.cacheWrite + estimate longWrite (2 * rates.input)
    let cost : Cost := {
      input, output, cacheRead, cacheWrite, total := input + output + cacheRead + cacheWrite
      totalFromProvider := usage.cost.totalFromProvider }
    { usage with cost := cost }

def Model.stream (model : Model) (request : ModelRequest) (emit : AgentEvent → IO Unit)
    (cancelled : BaseIO Bool) : IO Unit := do
  let some stream := model.transport.bind Provider.streamContext |
    throw (IO.userError s!"Unsupported API for {model.fullId}")
  let account (message : AssistantMessage) := { message with
    usage := model.cost message.usage, providerThinkingLevel := request.thinking }
  stream request (fun event => emit (match event with
    | .done message => .done (account message)
    | .error message => .error (account message)
    | other => other)) cancelled

end LeanPi.Interactive
