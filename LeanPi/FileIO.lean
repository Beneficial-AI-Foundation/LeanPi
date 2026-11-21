namespace LeanPi.FileIO

opaque Identity : NonemptyType.{0}

abbrev FileIdentity := Identity.type

@[extern "leanpi_read_regular"] opaque readRegular (path : @& String) :
    IO (FileIdentity × ByteArray)

@[extern "leanpi_write_in_place"] opaque writeInPlace (path : @& String) (content : @& ByteArray)
    (original : @& Option (FileIdentity × ByteArray)) : IO Unit

@[extern "leanpi_create_session"] opaque createSession (path : @& String) (content : @& ByteArray) :
    IO FileIdentity

@[extern "leanpi_append_session"] opaque appendSession (path : @& String) (identity : @& FileIdentity)
    (record header : @& ByteArray) (unterminatedSize : @& Option Nat) : IO Unit

end LeanPi.FileIO
