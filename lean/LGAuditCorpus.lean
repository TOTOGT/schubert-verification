import LGPathBijection
import LGTypeC
import LGRows
import LGAdmissible
import LGLowerSets
import LGLSEquiv
import LGConditional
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
import LGCanonical
import LGTele
import LGWeight
import LGEndpoint
import LGWeightId
import LGFidelity
import LGSigned
import LGDefect
import LGCosets
import LGStringDefect
import LGWalk
import LGWalkDichotomy
import LGShapes
import LGUnitWalk
import LGUnitString
import LGChain
import LGChainLong
import LGChainLong2
import LGChainWeight
import LGChainFamily
import LGChainFamily2
import LGChainFamily3
import LGChainSet
import LGChainShort
import LGChainLong3
import LGBridge1
import LGBridge2
import LGBridge3
import LGBridge4
import LGBridge5
import LGBridge6
import LGBridge7
import LGBridge8
import LGFinal
import LGNonVacuity

/-! Complete-corpus declaration audit.  Reports, per module, the number of user declarations
(theorem/def/opaque, excluding compiler-internal and implementation-detail names such as `_proof_n`,
`match_n`, `_private`), the number with non-standard axioms, and the number of internal names skipped.
`IdealRows` (third-party, Dan Hawkley, unchanged) is reported separately. -/
open Lean Elab Command Meta

def okAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

run_cmd do
  let env ← getEnv
  let lgMods : List Name := [`LGPathBijection, `LGTypeC, `LGRows, `LGAdmissible, `LGLowerSets,
    `LGLSEquiv, `LGConditional, `LGDemazure, `LGDescent, `LGPoly, `LGPolyBridge, `LGBraidField,
    `LGBraid, `LGBraidC, `LGCoxeter, `LGZeroHecke, `LGCharacter, `LGCanonical, `LGTele, `LGWeight,
    `LGEndpoint, `LGWeightId, `LGFidelity, `LGSigned, `LGDefect, `LGCosets,
    `LGStringDefect, `LGWalk, `LGWalkDichotomy, `LGShapes, `LGUnitWalk, `LGUnitString, `LGChain, `LGChainLong, `LGChainLong2, `LGChainWeight, `LGChainFamily, `LGChainFamily2, `LGChainFamily3, `LGChainSet, `LGChainShort, `LGChainLong3, `LGBridge1, `LGBridge2, `LGBridge3, `LGBridge4, `LGBridge5, `LGBridge6, `LGBridge7, `LGBridge8, `LGFinal, `LGNonVacuity]
  let allMods : List Name := `IdealRows :: lgMods
  let mut names : Array (Name × Name) := #[]
  let mut skipped : Nat := 0
  for (n, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if allMods.contains mod then
        if n.isInternal || n.isImplementationDetail then skipped := skipped + 1
        else match ci with
          | .thmInfo _ | .defnInfo _ | .opaqueInfo _ => names := names.push (mod, n)
          | .axiomInfo _ => logInfo m!"AXIOM-DECLARATION [{mod}] {n}"
          | _ => pure ()
  let sorted := names.qsort (fun a b => a.2.toString < b.2.toString)
  let mut bad : Nat := 0
  let mut perMod : Std.HashMap Name Nat := {}
  for (mod, n) in sorted do
    let axs ← liftCoreM <| (collectAxioms n)
    let isOk := axs.all (fun a => okAxioms.contains a)
    if !isOk then bad := bad + 1
    perMod := perMod.insert mod (perMod.getD mod 0 + 1)
    let kind := match env.find? n with
      | some (.thmInfo _) => "theorem" | some (.defnInfo _) => "def" | some (.opaqueInfo _) => "opaque" | _ => "other"
    logInfo m!"{if isOk then "OK " else "BAD"} [{mod}] {kind} {n} : {axs.toList}"
  for mod in allMods do
    logInfo m!"MODULE {mod}: {perMod.getD mod 0} declarations"
  let lgTotal := lgMods.foldl (fun acc md => acc + perMod.getD md 0) 0
  logInfo m!"SUMMARY: v9 complete corpus {sorted.size} user declarations ({lgTotal} in the LG modules, {perMod.getD `IdealRows 0} in third-party IdealRows), {bad} with non-standard axioms; {skipped} compiler-internal/implementation-detail names skipped (not counted)"
