import CODE.LeanPi.Powerline

namespace LeanPi.Extensions

def all : Array Extension := #[]

def forEditor (paths : Resources.Paths) : IO (Array Extension) := do
  if paths.compiledPackages.contains Powerline.package then return #[← Powerline.create paths]
  return #[]

end LeanPi.Extensions
