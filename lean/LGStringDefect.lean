import Mathlib
import LGDemazure

/-!
# LGStringDefect — rank-one string lemma: Demazure step from the string dichotomy

Let `R` be a rank-one datum (`α`, `c`, `c α = 2`).  A *string* of length `L` through the weight `μ`
with `⟨μ,α^∨⟩ = L` has weights `μ - kα`, `0 ≤ k ≤ L`.  If a finite family of such strings is the character
of a set `X`, and a subset `X'` meets each string either in its top element only or in the whole string,
then `char X = D_α (char X')`.  This is the exact algebraic content of the Demazure crystal recursion
at one simple root (the "string dichotomy" is the crystal-theoretic input and is NOT proved here;
it was verified computationally for the Schubert covers, see evidence/crystal_string_probe.py).
-/
namespace DM3LG
open Finset AddMonoidAlgebra
variable {m : ℕ}

namespace RankOne
variable (R : RankOne m)

/-- the character of a full string -/
noncomputable def strChar (μ : Lat m) (L : ℕ) : Lau m := ∑ k ∈ range (L + 1), eM (μ - k • R.α)

lemma sL_string (μ : Lat m) (L k : ℕ) (hL : R.c μ = L) (hk : k ≤ L) :
    R.sL (μ - k • R.α) = μ - (L - k) • R.α := by
  obtain ⟨d, rfl⟩ : ∃ d, L = k + d := ⟨L - k, by omega⟩
  rw [sL_apply, map_sub, map_nsmul, R.h, hL]
  simp only [Nat.add_sub_cancel_left, smul_eq_mul]
  push_cast
  module

/-- a full string is reflection invariant -/
lemma sA_strChar (μ : Lat m) (L : ℕ) (hL : R.c μ = L) : R.sA (R.strChar μ L) = R.strChar μ L := by
  unfold strChar
  rw [map_sum]
  have h1 : ∀ k ∈ range (L + 1), R.sA (eM (μ - k • R.α)) = eM (μ - (L - k) • R.α) := by
    intro k hk
    rw [sA_eM, R.sL_string μ L k hL (by simpa [Nat.lt_succ_iff] using hk)]
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_range_reflect (fun k => eM (μ - k • R.α)) (L + 1)

/-- `D` of the top element of a string is the full string -/
lemma D_top (μ : Lat m) (L : ℕ) (hL : R.c μ = L) : R.D (eM μ) = R.strChar μ L := by
  rw [D_eM, Dm_nonneg R μ (by omega), hL]
  simp [strChar]

/-- `D` fixes a full string -/
lemma D_strChar (hα : R.α ≠ 0) (μ : Lat m) (L : ℕ) (hL : R.c μ = L) :
    R.D (R.strChar μ L) = R.strChar μ L :=
  R.D_of_invariant hα _ (R.sA_strChar μ L hL)

/-- one string: the character of `{top}` or of the whole string maps to the whole string -/
lemma D_dichotomy (hα : R.α ≠ 0) (μ : Lat m) (L : ℕ) (hL : R.c μ = L) (full : Prop) [Decidable full] :
    R.D (∑ k ∈ range (L + 1), if (k = 0 ∨ full) then eM (μ - k • R.α) else 0) = R.strChar μ L := by
  by_cases hf : full
  · simp only [hf, or_true, if_true]
    exact R.D_strChar hα μ L hL
  · have : (∑ k ∈ range (L + 1), if (k = 0 ∨ full) then eM (μ - k • R.α) else 0) = eM μ := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb, hf]
      · intro h; simp at h
    rw [this]
    exact R.D_top μ L hL

/-- **String dichotomy ⇒ Demazure step.** -/
theorem demazure_step_of_string_dichotomy (hα : R.α ≠ 0) {σ : Type*} (s : Finset σ)
    (μ : σ → Lat m) (L : σ → ℕ) (hL : ∀ x, R.c (μ x) = L x) (full : σ → Prop) [DecidablePred full] :
    (∑ x ∈ s, R.strChar (μ x) (L x)) =
      R.D (∑ x ∈ s, ∑ k ∈ range (L x + 1), if (k = 0 ∨ full x) then eM (μ x - k • R.α) else 0) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun x _ => (R.D_dichotomy hα (μ x) (L x) (hL x) (full x)).symm)

end RankOne
end DM3LG

#print axioms DM3LG.RankOne.demazure_step_of_string_dichotomy
#print axioms DM3LG.RankOne.sA_strChar
