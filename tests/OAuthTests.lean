import LeanPi.OAuth

def main : IO Unit := do
  for (verifier, expected) in #[
    ("dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk",
      "E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM"),
    ("abc", "ungWv48Bz-pBQUDeXa4iI7ADYaOWF3qctBD_YfIAFa0")
  ] do
    unless (← LeanPi.OAuth.challenge verifier) == expected do
      throw (IO.userError "PKCE challenge did not match the test vector")
  IO.println "PKCE S256 vectors passed"
