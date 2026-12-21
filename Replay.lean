import Lean.CoreM
import Lean.Replay

/- Recheck a single project module against its imports. The project uses
   traditional (unsplit) olean files. Run in one process per module. -/
open Lean

def main (args : List String) : IO Unit := do
  let [modName] := args | throw (IO.userError "Expected a single module name")
  initSearchPath (← findSysroot)
  let file ← findOLean modName.toName
  if ← (OLeanLevel.server.adjustFileName file).pathExists then
    throw (IO.userError "Split olean file. Use the toolchain's full module loader.")
  let (data, _) ← readModuleData file
  let base ← importModules data.imports {}
  if data.constants.isEmpty then throw (IO.userError "No declarations to check")
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    decls := decls.insert c.name c
  discard <| base.toKernelEnv.replay decls
  IO.println s!"accepted {modName} ({decls.size} declarations)"
