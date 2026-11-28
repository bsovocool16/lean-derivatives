import Derivatives
import Lean
open Lean Elab Command

/-! Prints the axioms behind every theorem in the `Derivatives` package, grouped by axiom set.
Run with `lake env lean Axioms.lean`. -/

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut n : Nat := 0
  let mut groups : Std.HashMap (List String) Nat := {}
  for (nm, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      if (`Derivatives).isPrefixOf nm && !nm.isInternal then
        if (env.getModuleIdxFor? nm).isSome then
          let mod := env.header.moduleNames[(env.getModuleIdxFor? nm).get!]!
          let src := (← liftCoreM (findDeclarationRanges? nm)).isSome
          if (`Derivatives).isPrefixOf mod && src then
            n := n + 1
            let axs ← liftCoreM (collectAxioms nm)
            let key := (axs.toList.map toString |>.toArray.qsort (· < ·)).toList
            groups := groups.insert key (groups.getD key 0 + 1)
  logInfo m!"{n} theorems"
  for (k, c) in groups.toList do
    logInfo m!"{c} theorems use axioms {k}"
