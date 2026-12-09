import Mathlib
import LGCharacter

/-!
# LGCanonical — Theorem 1.1(a) stated along the canonical descent word (no Matsumoto needed)

The statement only needs ONE word per Schubert cell: the descent word `L` with
`wordAct L ω = signOfSet S0` and `|L| = nu`.  `AlgCharW`/`GeomIdW` are Prop-valued hypotheses
(not axioms).  Reduced-word independence is not used; it is not proved here.
-/
namespace DM3LG
open RankOne

variable {m : ℕ}

lemma signVec_signOfSet (S0 : Finset (Fin m)) : SignVec (signOfSet S0) := by
  intro j; unfold signOfSet; split_ifs <;> simp

/-- A canonical descent word for `S0`: acts on `ω` to give the sign vector, of length `nu`. -/
def IsDescentWord (S0 : Finset (Fin m)) (L : List (Fin m)) : Prop :=
  wordAct L omegaC = signOfSet S0 ∧ (L.length : ℤ) = nu (signOfSet S0)

theorem exists_descentWord (S0 : Finset (Fin m)) : ∃ L, IsDescentWord S0 L := by
  by_cases h : signOfSet S0 = omegaC
  · refine ⟨[], ?_, ?_⟩
    · simpa [wordAct] using h.symm
    · rw [h]; simp [nu_omega]
  · obtain ⟨L, i, -, h1, h2⟩ := descent_word (nu (signOfSet S0)).toNat (signOfSet S0) (signVec_signOfSet S0) h
      (Int.toNat_of_nonneg (nu_nonneg _)).symm
    exact ⟨L ++ [i], h1, h2⟩

def AlgCharW : Prop :=
  ∀ (S0 : Finset (Fin m)) (j : ℕ), 1 ≤ j → ∀ L, IsDescentWord S0 L →
    aug (Dword L (eM ((j : ℤ) • omegaC))) = Nat.card (IndPath j S0)

def GeomIdW (H : Finset (Fin m) → ℕ → ℕ) : Prop :=
  ∀ (S0 : Finset (Fin m)) (j : ℕ), 1 ≤ j → ∀ L, IsDescentWord S0 L →
    (H S0 j : ℤ) = aug (Dword L (eM ((j : ℤ) • omegaC)))

theorem theorem11a_canonical (H : Finset (Fin m) → ℕ → ℕ) (hA : AlgCharW (m := m))
    (hG : GeomIdW H) (S0 : Finset (Fin m)) {j : ℕ} (hj : 1 ≤ j) :
    H S0 j = Nat.card (MonoParityMap j (Dg S0)) := by
  obtain ⟨L, hL⟩ := exists_descentWord S0
  have h1 := hG S0 j hj L hL
  rw [hA S0 j hj L hL] at h1
  have : H S0 j = Nat.card (IndPath j S0) := by exact_mod_cast h1
  rw [this]; exact card_ind_eq hj

end DM3LG

open DM3LG in
#print axioms theorem11a_canonical
open DM3LG in
#print axioms exists_descentWord
