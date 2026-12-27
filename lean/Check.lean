import Bariz
import Lean

/-! Run with `lake lean Check.lean` to check every problem against the collection index. -/

open Lean

run_cmd do
  let env ← getEnv
  let some root := env.getModuleIdx? `Bariz | throwError "Missing Bariz.lean"
  let imports := env.header.moduleData[root.toNat]!.imports
  let count ← IO.mkRef (0 : Nat)
  forEachModuleInDir "Bariz" fun path => do
    let mod := `Bariz ++ path
    unless imports.any (fun i => i.module == mod && i.isExported) do
      throwError "Add 'public import {mod}' to Bariz.lean"
    let some idx := env.getModuleIdx? mod | throwError "Could not load {mod}"
    let decls := env.header.moduleData[idx.toNat]!.constants
    let solution := mod ++ `solution
    unless decls.any (fun d => d.name == solution && d.isTheorem) do
      throwError "Expected public theorem {solution} in {mod}"
    -- Check helper lemmas too, including ones the final proof no longer uses.
    for d in decls do
      for ax in ← collectAxioms d.name do
        unless ax ∈ [`propext, `Classical.choice, `Quot.sound] do
          throwError "{d.name} depends on an unexpected axiom {ax}"
    count.modify (· + 1)
  logInfo m!"Problem files checked: {← count.get}"
