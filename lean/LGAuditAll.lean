import LGDemazure
import LGDescent
import LGPoly
import LGPolyBridge
import LGBraidField
import LGBraid
import LGBraidC
import LGCoxeter
import LGZeroHecke
import LGCharacter

/-! Declaration-by-declaration axiom audit of the Demazure / Coxeter / 0-Hecke modules.
Prints one line per user declaration (internal/auxiliary names skipped) and a summary. -/
open Lean Elab Command Meta

def okAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

run_cmd do
  let env ← getEnv
  let mods : List Name := [`LGDemazure, `LGDescent, `LGPoly, `LGPolyBridge, `LGBraidField,
    `LGBraid, `LGBraidC, `LGCoxeter, `LGZeroHecke, `LGCharacter]
  let mut total : Nat := 0
  let mut bad : Nat := 0
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if mods.contains mod && !n.isInternal && !n.isImplementationDetail then
        match ci with
        | .thmInfo _ | .defnInfo _ | .opaqueInfo _ => names := names.push n
        | _ => pure ()
  let sorted := names.qsort (fun a b => a.toString < b.toString)
  for n in sorted do
    let axs ← liftCoreM <| (collectAxioms n)
    total := total + 1
    let isOk := axs.all (fun a => okAxioms.contains a)
    if !isOk then bad := bad + 1
    logInfo m!"{if isOk then "OK " else "BAD"} {n} : {axs.toList}"
  logInfo m!"SUMMARY: {total} declarations audited, {bad} with non-standard axioms"
