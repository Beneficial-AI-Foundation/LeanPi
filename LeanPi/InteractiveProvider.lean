import LeanPi.Interactive
import Std.Time.DateTime.Timestamp

namespace LeanPi.Interactive

/-- Temporary entry point while the session and tool-running agent is integrated. -/
def providerAgent (provider : Provider) (model : String) : IO Agent := do
  let newInfo : IO SessionInfo := do
    let time ← Std.Time.Timestamp.now
    return { id := toString time.toMillisecondsSinceUnixEpoch.val, model }
  let info ← IO.mkRef (← newInfo)
  return {
    models := pure #[model]
    switchModel := fun _ => pure ()
    newSession := do info.set (← newInfo)
    sessionInfo := info.get
    nameSession := fun name => info.modify fun session => { session with name }
    submit := fun prompt emit cancelled => provider.stream prompt (fun event => emit (.agent event)) cancelled
  }

end LeanPi.Interactive
