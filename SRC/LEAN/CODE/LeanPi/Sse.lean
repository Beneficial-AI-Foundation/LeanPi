import CODE.LeanPi.Compat

namespace LeanPi.Sse

structure Event where
  event : String := "message"
  data : String
  deriving BEq, Repr

structure Parser where
  private mk ::
  line : ByteArray := ByteArray.empty
  firstLine : Bool := true
  skipLf : Bool := false
  name : String := ""
  data : Array String := #[]
  dataBytes : Nat := 0
  deriving Inhabited

def empty : Parser := {}

def Parser.pendingBytes (parser : Parser) : Nat :=
  parser.line.size + parser.name.utf8ByteSize + parser.dataBytes

private def dispatch (parser : Parser) : Parser × Option Event :=
  let event := if parser.name.isEmpty then "message" else parser.name
  let ready := if parser.data.isEmpty then none
    else some { event, data := String.intercalate "\n" parser.data.toList }
  ({ parser with name := "", data := #[], dataBytes := 0 }, ready)

private def endLine (parser : Parser) : Parser × Option Event := Id.run do
  let mut line := String.fromUTF8Lossy parser.line
  if parser.firstLine && line.startsWith (String.singleton (Char.ofNat 0xfeff)) then
    line := (line.drop 1).toString
  let parser := { parser with line := ByteArray.empty, firstLine := false }
  if line.isEmpty then return dispatch parser
  let field := line.takeWhile (· != ':')
  let rest := line.drop field.positions.length
  let value := (rest.drop (if rest.startsWith ": " then 2 else 1)).toString
  match field.toString with
  | "event" => return ({ parser with name := value }, none)
  | "data" => return ({ parser with
      data := parser.data.push value, dataBytes := parser.dataBytes + value.utf8ByteSize + 1 }, none)
  | _ => return (parser, none)

/-- Carry split lines and UTF-8 code points across chunks. CR, LF and CRLF each end one line. -/
def feed (parser : Parser) (bytes : ByteArray) : Parser × Array Event := Id.run do
  let mut state := parser
  let mut events := #[]
  for byte in bytes do
    let skip := state.skipLf && byte == 10
    state := { state with skipLf := false }
    unless skip do
      if byte == 10 || byte == 13 then
        let (next, event) := endLine state
        state := { next with skipLf := byte == 13 }
        if let some event := event then events := events.push event
      else
        state := { state with line := state.line.push byte }
  return (state, events)

/-- Pi also accepts a final event without a trailing blank line. -/
def finish (parser : Parser) : Option Event :=
  let parser := if parser.line.isEmpty then parser else (endLine parser).1
  (dispatch parser).2

end LeanPi.Sse
