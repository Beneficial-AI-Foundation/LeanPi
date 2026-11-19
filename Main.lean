import LeanPi.AgentPrint

def main (args : List String) : IO UInt32 := do
  if args.contains "-p" || args.contains "--print" then
    LeanPi.AgentPrint.run args
  else
    (← IO.getStderr).putStrLn "Usage: leanpi -p \"<prompt>\""
    return 2
