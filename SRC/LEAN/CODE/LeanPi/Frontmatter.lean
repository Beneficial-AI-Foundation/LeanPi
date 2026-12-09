import Lean.Data.Json
import CODE.LeanPi.Compat.Json

namespace LeanPi.Frontmatter
open Lean

@[extern "leanpi_yaml_fields"]
private opaque yamlFields (text : @& String) : IO (Array (String × String × Nat))

structure Document where
  fields : Json := Json.mkObj []
  body : String

private def plain (value : String) : Json :=
  if ["true", "True", "TRUE"].contains value then toJson true
  else if ["false", "False", "FALSE"].contains value then toJson false
  else if ["", "~", "null", "Null", "NULL", ".inf", ".Inf", ".INF", ".nan", ".NaN", ".NAN",
      "-.inf", "+.inf", "-.Inf", "+.Inf", "-.INF", "+.INF"].contains value then .null
  else if (value.startsWith "0x" && (value.drop 2).toString.toList.all Char.isHexDigit) ||
      (value.startsWith "0o" && (value.drop 2).toString.toList.all (fun c => '0' <= c && c <= '7')) ||
      (value.toInt?).isSome then .null
  else match Compat.Json.parse value with
    | .ok (.num _) => .null
    | _ => toJson value

def parse (text : String) : IO Document := do
  let text := if text.startsWith "\uFEFF" then (text.drop 1).toString else text
  let text := (text.replace "\r\n" "\n").replace "\r" "\n"
  let lines := text.splitOn "\n"
  let "---" :: tail := lines | return { body := text }
  let (header, rest) := tail.span (fun line => line != "---")
  let _ :: body := rest | return { body := text }
  let mut fields := []
  for (key, value, kind) in ← yamlFields (String.intercalate "\n" header) do
    if (fields.lookup key).isSome then throw (IO.userError s!"Duplicate frontmatter key {key}")
    let value := match kind with
      | 1 => plain value
      | 2 => toJson value
      | 3 => toJson (value.toLower == "true")
      | _ => .null
    fields := (key, value) :: fields
  return { fields := Json.mkObj fields, body := (String.intercalate "\n" body).trimAscii.toString }

end LeanPi.Frontmatter
