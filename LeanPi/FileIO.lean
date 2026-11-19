namespace LeanPi.FileIO

opaque Identity : NonemptyType.{0}

abbrev FileIdentity := Identity.type

@[extern "leanpi_read_regular"] opaque readRegular (path : @& String) :
    IO (FileIdentity × ByteArray)

@[extern "leanpi_replace_file"] opaque replace (path : @& String) (content : @& ByteArray)
    (original : @& Option (FileIdentity × ByteArray)) : IO Unit

end LeanPi.FileIO
