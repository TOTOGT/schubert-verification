# Hypothesis audit (item 6): is anything hidden in the hypotheses?
Scope: the three milestone theorems. Author-reported; the checks below are reproducible from transcripts/LGTargets.txt and the sources, and are for independent review.

1. `weightedIdConcrete : WeightedIdConcrete`. Binder telescope = `{m : ℕ}` only (LGTargets). `WeightedIdConcrete` unfolds to `forall S0 j, 1<=j -> forall L, IsDescentWord S0 L -> Dword L (eM (j•omegaC)) = wgfMaps j S0` (LGWeightId.lean:66). No hypothesis. Closure 821 project constants (729 theorems, 88 definitions); axioms propext, Classical.choice, Quot.sound only.
2. `algCharW_proved : AlgCharW := algCharW_of_weighted weightedIdConcrete` (LGFinal). Same closure plus `algCharW_of_weighted`, `aug_wgfMaps`, `card_ind_eq`. 1080 constants. Conclusion `aug (Dword ...) = Nat.card (IndPath j S0)`.
3. `theorem11a_geom_only (H) (hG : GeomIdW H) (S0) {j} (hj : 1<=j) : H S0 j = Nat.card (MonoParityMap j (Dg S0))`. The ONLY hypothesis is `hG : GeomIdW H`, i.e. `(H S0 j : ℤ) = aug (Dword L (eM (j•omegaC)))` for every descent word (LGCanonical.lean:36). 1104 constants.

Checks for hidden conclusions:
* Character identity: not in a hypothesis. The only identity assumed anywhere is (G1) = `GeomIdW`, which equates the abstract count H with the Demazure-character augmentation; the Demazure character computation itself (`Dword ... = wgfMaps ...`) is the proved theorem, not assumed.
* Admissibility preservation: `Adm`/`Cont`/`chainX`/`MonoParityMap` are definitions with no theorem-valued fields; the preservation of admissibility under root-operator steps is proved (LGChain*, LGBridge*), not hypothesised.
* Crystal-string dichotomy: the generic recursion `StrFam.recursion` takes a structure `StrFam` whose fields are discharged by compiled instances `strFam_short` / `strFam_long`; the dichotomy hypothesis is discharged via `dichotomy_of_first_segment` and lifting lemmas. To be re-checked by the reviewer: grep for the fields of `StrFam` and confirm each instance is a theorem, not an assumption.
* Axioms: audit transcript reports no non-standard axioms; static scan finds no `axiom` declarations or `sorry`.
* Non-vacuity: `geomIdW_satisfiable` shows `GeomIdW` is satisfiable (by H := Nat.card IndPath, using `algCharW_proved`). This shows the hypothesis is consistent; it does NOT show (G1) holds for Schubert varieties.
* Limits: statement-fidelity (do these Lean statements express the manuscript's Theorem 1.1(a)?) is not established by compilation and needs reviewer judgement; see CORRESPONDENCE.md v9 section for the mapping and the open conventions.
