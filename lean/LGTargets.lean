import LGFinal
import LGNonVacuity
open Lean Elab Command Meta

/-! Inspection of the three milestone theorems: exact statements, binder telescopes (hypotheses),
transitive dependency projClosure inside the project, and axioms. -/

def projMods : List Name := [`IdealRows, `LGPathBijection, `LGTypeC, `LGRows, `LGAdmissible, `LGLowerSets,
    `LGLSEquiv, `LGConditional, `LGDemazure, `LGDescent, `LGPoly, `LGPolyBridge, `LGBraidField,
    `LGBraid, `LGBraidC, `LGCoxeter, `LGZeroHecke, `LGCharacter, `LGCanonical, `LGTele, `LGWeight,
    `LGEndpoint, `LGWeightId, `LGFidelity, `LGSigned, `LGDefect, `LGCosets, `LGStringDefect, `LGWalk,
    `LGWalkDichotomy, `LGShapes, `LGUnitWalk, `LGUnitString, `LGChain, `LGChainLong, `LGChainLong2,
    `LGChainWeight, `LGChainFamily, `LGChainFamily2, `LGChainFamily3, `LGChainSet, `LGChainShort,
    `LGChainLong3, `LGBridge1, `LGBridge2, `LGBridge3, `LGBridge4, `LGBridge5, `LGBridge6, `LGBridge7,
    `LGBridge8, `LGFinal, `LGNonVacuity]

def inProj (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => projMods.contains env.header.moduleNames[idx.toNat]!
  | none => false

partial def projClosure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n || !inProj env n then projClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => projClosure env rest seen
      | some ci =>
        let cs := ci.type.getUsedConstants.toList ++ (match ci with | .thmInfo v => v.value.getUsedConstants.toList | .defnInfo v => v.value.getUsedConstants.toList | .opaqueInfo v => v.value.getUsedConstants.toList | _ => [])
        projClosure env (cs ++ rest) seen

def showTarget (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some ci := env.find? n | logInfo m!"MISSING {n}"; return
  liftTermElabM do
    forallTelescope ci.type fun xs body => do
      logInfo m!"=== {n}"
      logInfo m!"STATEMENT: {ci.type}"
      for x in xs do
        logInfo m!"  BINDER {← inferType x}"
      logInfo m!"  CONCLUSION: {body}"
  let cl := projClosure env [n] {}
  let names := cl.toList.toArray.qsort (fun a b => a.toString < b.toString)
  let mut nthm : Nat := 0
  let mut ndef : Nat := 0
  for m in names do
    match env.find? m with
    | some (.thmInfo _) => nthm := nthm + 1
    | some (.defnInfo _) => ndef := ndef + 1
    | _ => pure ()
  let axs ← liftCoreM <| collectAxioms n
  logInfo m!"TRANSITIVE project projClosure of {n}: {names.size} constants ({nthm} theorems, {ndef} definitions); axioms {axs.toList}"
  let mods := names.foldl (fun (acc : List Name) m => match env.getModuleIdxFor? m with
    | some i => let md := env.header.moduleNames[i.toNat]!; if acc.contains md then acc else md :: acc
    | none => acc) []
  logInfo m!"MODULES used: {mods.reverse}"
  for m in names do
    if let some (.defnInfo _) := env.find? m then logInfo m!"  DEF {m}"
    if let some (.thmInfo _) := env.find? m then logInfo m!"  THM {m}"

run_cmd do
  showTarget `DM3LG.weightedIdConcrete
  showTarget `DM3LG.algCharW_proved
  showTarget `DM3LG.theorem11a_geom_only
  showTarget `DM3LG.weighted_all_reduced_minrep
  showTarget `DM3LG.geomIdW_satisfiable
  showTarget `DM3LG.WeightedIdConcrete
  showTarget `DM3LG.AlgCharW
  showTarget `DM3LG.GeomIdW
