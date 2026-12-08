import CODE.LeanPi.Interactive

namespace LeanPi.Interactive
open Lean

private def reply (model text : String) : AssistantMessage :=
  { api := "scripted", provider := "fixture", model, timestamp := 1
    content := #[.text { text }]
    usage := { input := 17, output := 13, totalTokens := 30, cost := { total := 0.002 } } }

private def fixturePrompt (prompt : String) : Message :=
  .user { content := .text prompt, timestamp := 1 }

/-- Offline scripted UI fixture. It never opens a provider or a session file. -/
def fixtureAgent : IO Agent := do
  let models := #["fixture/fast", "fixture/precise"]
  let model ← IO.mkRef models[0]!
  let session ← IO.mkRef ("fixture-session", "")
  let messages ← IO.mkRef (#[] : Array Message)
  return {
    models := pure (models.map fun id => { id, label := id })
    switchModel := model.set
    sessionInfo := do
      let (id, name) ← session.get
      return { id, name, model := ← model.get, contextWindow := some 100 }
    newSession := do
      session.set ("fixture-new", "")
      messages.set #[]
    nameSession := fun name => session.modify (fun (id, _) => (id, name))
    sessions := pure #[{ id := "fixture-archive", label := "Archived fixture" }]
    resume := fun id => do
      session.set (id, "Archived fixture")
      messages.set #[fixturePrompt "Archive prompt", .assistant (reply (← model.get) "Archive answer")]
    tree := pure #[{ id := "root", label := "Session root" }]
    navigate := fun _ => messages.set #[]
    messages := messages.get
    submit := fun prompt emit cancelled => do
      let model ← model.get
      let first := reply model "Streaming fixture…"
      let thinking := ContentBlock.thinking { thinking := "Checking fixture" }
      let first := { first with content := #[thinking] ++ first.content }
      messages.modify (·.push (fixturePrompt prompt))
      emit (.agent (.messageEnd (fixturePrompt prompt)))
      emit (.agent (.start first))
      emit (.agent (.textDelta 1 "Streaming fixture…" first))
      IO.sleep 250
      let text := "Streaming fixture… done. 界\n\n## A code block\n```lean\n#eval 21 * 2\n```"
      let call := { id := "fixture-call", name := "fixture", arguments := Json.mkObj [("input", toJson 42)] }
      let final := { (reply model text) with content := #[thinking, .text { text }, .toolCall call] }
      emit (.agent (.toolCallEnd 2 call final))
      let result : ToolResultMessage := {
        toolCallId := call.id, toolName := call.name, isError := false, timestamp := 2
        content := #[.text { text := "Fixture tool result: 42\nExpanded result line" }] }
      emit (.toolResult result)
      if prompt.startsWith "pty prompt" then
        for _ in [:600] do
          if ← cancelled then break
          IO.sleep 20
      let aborted ← cancelled
      let final := { final with stopReason := if aborted then .aborted else .stop }
      messages.modify (fun saved => saved.push (.assistant final) |>.push (.toolResult result))
      emit (.agent (if aborted then .error final else .done final))
      emit (.agent (.messageEnd (.assistant final)))
  }

end LeanPi.Interactive
