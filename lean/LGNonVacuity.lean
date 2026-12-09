import Mathlib
import LGFinal
import LGCoxeter

/-!
# LGNonVacuity — what `weightedIdConcrete` does and does not say about words

1. `geomIdW_satisfiable`: the hypothesis `GeomIdW` of `theorem11a_geom_only` is satisfiable (so the theorem is not
   vacuous); this says nothing about whether the *geometric* Hilbert function satisfies it — that is (G1).
2. `isDescentWord_of_reduced`: every reduced word of a minimal coset representative of `W·ω ∋ signOfSet S0` is an
   `IsDescentWord` for `S0` (hence `weightedIdConcrete` applies to ALL such reduced words, not to one chosen word).
3. This is NOT general reduced-word independence (Matsumoto) for arbitrary `w ∈ W(C_m)`; that remains open.
-/
namespace DM3LG

variable {m : ℕ}

theorem geomIdW_satisfiable : ∃ H : Finset (Fin m) → ℕ → ℕ, GeomIdW H :=
  ⟨fun S0 j => Nat.card (IndPath j S0), fun S0 j hj L hL => (algCharW_proved S0 j hj L hL).symm⟩

theorem isDescentWord_of_reduced {S0 : Finset (Fin m)} {w : WC m} (hw : IsMinRep w (signOfSet S0))
    {L : List (Fin m)} (hL : (csC m).IsReduced L) (hLw : (csC m).wordProd L = w) : IsDescentWord S0 L := by
  refine ⟨?_, ?_⟩
  · rw [← rho_wordProd, hLw]; exact hw.1
  · have h1 := hL.eq
    rw [hLw] at h1
    rw [← h1]; exact hw.2

theorem weighted_all_reduced_minrep {S0 : Finset (Fin m)} {w : WC m} (hw : IsMinRep w (signOfSet S0)) {j : ℕ}
    (hj : 1 ≤ j) {L : List (Fin m)} (hL : (csC m).IsReduced L) (hLw : (csC m).wordProd L = w) :
    Dword L (eM ((j : ℤ) • omegaC)) = wgfMaps j S0 :=
  weightedIdConcrete S0 j hj L (isDescentWord_of_reduced hw hL hLw)

theorem weighted_reduced_words_agree {S0 : Finset (Fin m)} {w : WC m} (hw : IsMinRep w (signOfSet S0)) {j : ℕ}
    (hj : 1 ≤ j) {L L' : List (Fin m)} (hL : (csC m).IsReduced L) (hLw : (csC m).wordProd L = w)
    (hL' : (csC m).IsReduced L') (hLw' : (csC m).wordProd L' = w) :
    Dword L (eM ((j : ℤ) • omegaC)) = Dword L' (eM ((j : ℤ) • omegaC)) := by
  rw [weighted_all_reduced_minrep hw hj hL hLw, weighted_all_reduced_minrep hw hj hL' hLw']

end DM3LG
#print axioms DM3LG.geomIdW_satisfiable
#print axioms DM3LG.isDescentWord_of_reduced
#print axioms DM3LG.weighted_all_reduced_minrep
#print axioms DM3LG.weighted_reduced_words_agree
