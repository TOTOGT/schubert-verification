import Mathlib
import LGCoxeter
import LGConditional

/-!
# LGCharacter — split of the combined hypothesis `hLS`, and weighted generating functions

Nothing here is an axiom.  `AlgChar`, `GeomId`, `WeightedId` are `Prop`-valued *statements*;
theorems take them as explicit hypotheses.  Not proved here: any of the three.
-/
namespace DM3LG
open RankOne

variable {m : ℕ}

/-- Convention (not proved to match the manuscript's labelling): the sign vector of a set `S0`,
entry `-1` at the reversed index of each element. -/
def signOfSet (S0 : Finset (Fin m)) : Lat m := fun j => if Fin.rev j ∈ S0 then -1 else 1

/-- Weighted generating function of a finite family with lattice-valued weight. -/
noncomputable def wgf {ι : Type*} [Fintype ι] (wt : ι → Lat m) : Lau m := ∑ x, eM (wt x)

lemma aug_wgf {ι : Type*} [Fintype ι] (wt : ι → Lat m) : aug (wgf wt) = Fintype.card ι := by
  simp [wgf, map_sum, aug_eM]

lemma aug_wgf_natCard {ι : Type*} [Finite ι] (wt : ι → Lat m) :
    haveI := Fintype.ofFinite ι; aug (wgf wt) = Nat.card ι := by
  letI := Fintype.ofFinite ι
  rw [aug_wgf, Nat.card_eq_fintype_card]

/-- Algebraic character statement: the augmentation of the Demazure word applied to `e^{jω}`
(independent of the chosen reduced word) equals the LS-path count. -/
def AlgChar : Prop :=
  ∀ (S0 : Finset (Fin m)) (j : ℕ), 1 ≤ j → ∀ (w : WC m) (L : List (Fin m)),
    IsMinRep w (signOfSet S0) → (csC m).IsReduced L → (csC m).wordProd L = w →
    aug (Dword L (eM ((j : ℤ) • omegaC))) = Nat.card (IndPath j S0)

/-- Geometric identification: the Hilbert function `H` (of the Schubert variety) is the
augmentation of the Demazure character. -/
def GeomId (H : Finset (Fin m) → ℕ → ℕ) : Prop :=
  ∀ (S0 : Finset (Fin m)) (j : ℕ), 1 ≤ j → ∀ (w : WC m) (L : List (Fin m)),
    IsMinRep w (signOfSet S0) → (csC m).IsReduced L → (csC m).wordProd L = w →
    (H S0 j : ℤ) = aug (Dword L (eM ((j : ℤ) • omegaC)))

/-- Weighted identity (verified numerically only): Demazure character = weighted sum over a family. -/
def WeightedId {ι : Finset (Fin m) → ℕ → Type} [∀ S j, Fintype (ι S j)]
    (wt : ∀ S j, ι S j → Lat m) : Prop :=
  ∀ (S0 : Finset (Fin m)) (j : ℕ), 1 ≤ j → ∀ (w : WC m) (L : List (Fin m)),
    IsMinRep w (signOfSet S0) → (csC m).IsReduced L → (csC m).wordProd L = w →
    Dword L (eM ((j : ℤ) • omegaC)) = wgf (wt S0 j)

/-- Split form of Theorem 1.1(a): the combined `hLS` replaced by `AlgChar` + `GeomId`, plus the
existence of a minimal representative and reduced word for the given `S0` (explicit hypothesis). -/
theorem theorem11a_split (H : Finset (Fin m) → ℕ → ℕ) (hA : AlgChar (m := m)) (hG : GeomId H)
    (S0 : Finset (Fin m)) {j : ℕ} (hj : 1 ≤ j) (w : WC m) (L : List (Fin m))
    (hw : IsMinRep w (signOfSet S0)) (hL : (csC m).IsReduced L) (hLw : (csC m).wordProd L = w) :
    H S0 j = Nat.card (MonoParityMap j (Dg S0)) := by
  have h1 := hG S0 j hj w L hw hL hLw
  have h2 := hA S0 j hj w L hw hL hLw
  rw [h2] at h1
  have : H S0 j = Nat.card (IndPath j S0) := by exact_mod_cast h1
  rw [this]; exact card_ind_eq hj

end DM3LG

open DM3LG in
#print axioms theorem11a_split
open DM3LG in
#print axioms aug_wgf
