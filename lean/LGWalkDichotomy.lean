import Mathlib
import LGWalk

/-!
# LGWalkDichotomy — top-only / full-string dichotomy and the character recursion for string families

If membership in the sub-family `P'` is decided by the first segment alone (predicate `Q`), and the top of every
string is in `P'`, then `P'` meets each `FStep`-string in the top only or in the whole string
(`dichotomy_of_first_segment`), and the sum of the full string characters equals `D_α` of the `P'`-character
(`string_family_recursion`).  The hypotheses `htop`, the `FStep`-chain structure of the strings and the
identification of `P'` by its first segment are NOT proved here; they are the model-specific inputs.
-/
namespace DM3LG
open Finset

variable {m : ℕ} {S : Type*} {d : S → ℤ} {r : S → S}

/-- **Dichotomy.** -/
theorem dichotomy_of_first_segment (hr : ∀ x, d (r x) = - d x) {N L : ℕ} (hN : 1 ≤ N) (P : ℕ → ℕ → S)
    (hP : ∀ k, k < L → FStep d r N (P k) (P (k + 1))) (Q : S → Prop) (htop : Q (P 0 0)) :
    ∀ k, k ≤ L → (Q (P k 0) ↔ (k = 0 ∨ Q (P 1 0))) := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0; simp [htop]
  · rw [first_segment_const hr hN P hP k hpos hk]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · omega
      · exact h

/-- **Character recursion for a family of strings.** -/
theorem string_family_recursion (R : RankOne m) (hα : R.α ≠ 0) (hr : ∀ x, d (r x) = - d x)
    {ι : Type*} (s : Finset ι) {N : ℕ} (hN : 1 ≤ N) (P : ι → ℕ → ℕ → S) (μ : ι → Lat m) (L : ι → ℕ)
    (hL : ∀ x, R.c (μ x) = L x) (hP : ∀ x, ∀ k, k < L x → FStep d r N (P x k) (P x (k + 1)))
    (Q : S → Prop) [DecidablePred Q] (htop : ∀ x, Q (P x 0 0)) :
    (∑ x ∈ s, R.strChar (μ x) (L x)) =
      R.D (∑ x ∈ s, ∑ k ∈ range (L x + 1), if Q (P x k 0) then eM (μ x - k • R.α) else 0) := by
  classical
  rw [R.demazure_step_of_string_dichotomy hα s μ L hL (fun x => Q (P x 1 0))]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun k hk => ?_))
  have hk' : k ≤ L x := by simpa [Nat.lt_succ_iff] using hk
  have := dichotomy_of_first_segment hr hN (P x) (hP x) Q (htop x) k hk'
  simp only [this]

end DM3LG

#print axioms DM3LG.dichotomy_of_first_segment
#print axioms DM3LG.string_family_recursion
