/-
Copyright (c) 2019 Gabriel Ebner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Gabriel Ebner, Marc Huisinga
-/
import Lean.Data.Json.Basic
import Lean.Data.Json.Parser

/-!
Backport of the two input checks that Lean 4.36 added to `Lean.Json.parse`: objects with a
duplicate key are rejected, and so are positive exponents above 100000. Lean 4.35 keeps the last
value of a duplicate key and accepts exponents up to `USize.size`.

Adapted from `src/lean/Lean/Data/Json/Parser.lean` in Lean 4.36.0, whose license text is in
`LICENSE-Lean` in this directory. Only the definitions that changed are copied; the rest of the
parser is the one in Lean 4.35. Delete this module when moving to Lean 4.36 or later, and call
`Lean.Json.parse` again.
-/

open Lean Std.Internal.Parsec Std.Internal.Parsec.String

namespace LeanPi.Compat.Json.Parser

@[inline]
private def exponent (value : JsonNumber) : Parser JsonNumber := do
  if ← isEof then
    return value
  else
    let c ← peek!
    if c == 'e' || c == 'E' then
      skip
      let c ← peek!
      if c == '-' then
        skip
        let n ← Lean.Json.Parser.natMaybeZero
        return value.shiftr n
      else
        if c = '+' then skip
        let n ← Lean.Json.Parser.natMaybeZero
        -- `shiftl` currently consumes time/memory linear in n,
        -- and panics in `Nat.pow` for sufficiently large n.
        -- This could be improved by supporting positive exponents in `JsonNumber`.
        if n > 100_000 then fail "exponent too large"
        return value.shiftl n
    else
      return value

private def num : Parser JsonNumber := do
  let res : JsonNumber ← Lean.Json.Parser.numWithDecimals
  exponent res

mutual

  private partial def arrayCore (acc : Array Json) : Parser (Array Json) := do
    let hd ← anyCore
    let acc' := acc.push hd
    let c ← any
    if c == ']' then
      ws
      return acc'
    else if c == ',' then
      ws
      arrayCore acc'
    else
      fail "unexpected character in array"

  private partial def objectCore (kvs : Std.TreeMap.Raw String Json) :
      Parser (Std.TreeMap.Raw String Json) := do
    Lean.Json.Parser.lookahead (fun c => c == '"') "\""; skip;
    let k ← Lean.Json.Parser.str; ws
    if kvs.contains k then fail s!"duplicate object key {k.quote}"
    Lean.Json.Parser.lookahead (fun c => c == ':') ":"; skip; ws
    let v ← anyCore
    let c ← any
    if c == '}' then
      ws
      return kvs.insert k v
    else if c == ',' then
      ws
      objectCore (kvs.insert k v)
    else
      fail "unexpected character in object"

  partial def anyCore : Parser Json := do
    let c ← peek!
    if c == '[' then
      skip; ws
      let c ← peek!
      if c == ']' then
        skip; ws
        return Json.arr (Array.mkEmpty 0)
      else
        let a ← arrayCore (Array.mkEmpty 4)
        return Json.arr a
    else if c == '{' then
      skip; ws
      let c ← peek!
      if c == '}' then
        skip; ws
        return Json.obj ∅
      else
        let kvs ← objectCore ∅
        return Json.obj kvs
    else if c == '\"' then
      skip
      let s ← Lean.Json.Parser.str
      ws
      return Json.str s
    else if c == 'f' then
      skipString "false"; ws
      return Json.bool false
    else if c == 't' then
      skipString "true"; ws
      return Json.bool true
    else if c == 'n' then
      skipString "null"; ws
      return Json.null
    else if c == '-' || ('0' <= c && c <= '9') then
      let n ← num
      ws
      return Json.num n
    else
      fail "unexpected input"

end

private def any : Parser Json := do
  ws
  let res ← anyCore
  eof
  return res

end Parser

/-- Parses a JSON value, surrounded by optional whitespace. Objects with duplicate keys are rejected. -/
def parse (s : String) : Except String Lean.Json :=
  Parser.run Parser.any s

-- Lean 4.35's `Lean.Json.parse` accepts the first three inputs.
#guard parse "{\"a\":1,\"a\":2}" matches .error _
#guard parse "{\"x\":[{\"a\":1,\"a\":2}]}" matches .error _
#guard parse "1e100001" matches .error _
#guard parse " {\"a\":[1e100000,-2.5E-3,true,null],\"b\":{\"a\":\"\\u00e9\"}} " matches .ok _

end LeanPi.Compat.Json
