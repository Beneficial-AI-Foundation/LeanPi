namespace LeanPi

@[extern "leanpi_curl_version"] opaque curlVersion : Unit → IO String

namespace Curl

opaque Handle : NonemptyType
abbrev Request := Handle.type

inductive Pull where
  | chunk (bytes : ByteArray)
  | timeout
  | eof

@[extern "leanpi_curl_open"] private opaque openRaw
    (method url : @& String) (headers : @& Array String) (body : @& ByteArray) : IO Request

/-- Open an HTTP request. Each handle belongs to one task, which drives all its operations. -/
def openRequest (method url : String) (headers : Array (String × String) := #[])
    (body : ByteArray := ByteArray.empty) : IO Request := do
  let token (value : String) := !value.isEmpty && value.toList.all fun c =>
    (c.toNat < 128 && c.isAlphanum) || "!#$%&'*+-.^_`|~".contains c
  let safe (value : String) := value.toList.all fun c =>
    c == '\t' || (c >= ' ' && c != '\x7f')
  unless token method && safe url && headers.all (fun (name, value) => token name && safe value) do
    throw (IO.userError "Invalid HTTP request metadata")
  openRaw method url (headers.map fun (name, value) =>
    if value.isEmpty then name ++ ";" else name ++ ": " ++ value) body

@[extern "leanpi_curl_next"] private opaque nextRaw
    (req : @& Request) (timeoutMs : UInt32) : IO (Option ByteArray)

/-- Wait for body bytes, EOF, or the poll deadline. Transport failures raise an IO error. -/
def next (req : Request) (timeoutMs : UInt32) : IO Pull := do
  match ← nextRaw req timeoutMs with
  | none => return .eof
  | some bytes => return if bytes.isEmpty then .timeout else .chunk bytes

/-- Zero until the final response headers have arrived. -/
@[extern "leanpi_curl_status"] opaque status (req : @& Request) : IO Nat

/-- Final response header lines as received, excluding the status line and trailers. -/
@[extern "leanpi_curl_headers"] opaque headers (req : @& Request) : IO ByteArray

@[extern "leanpi_curl_abort"] opaque abort (req : @& Request) : IO Unit
@[extern "leanpi_curl_close"] opaque close (req : @& Request) : IO Unit

end Curl
end LeanPi
