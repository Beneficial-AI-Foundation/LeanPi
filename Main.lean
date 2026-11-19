import LeanPi.Curl
def main : IO Unit := do IO.println (← LeanPi.curlVersion ())
