import LGPoly
open Polynomial Finset

namespace DM3LG

lemma antidiff_pow : ∀ r : ℕ, ∃ F : ℚ[X], F.natDegree ≤ r + 1 ∧
    ∀ x : ℚ, F.eval (x + 1) - F.eval x = x ^ r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    choose! F hF using ih
    refine ⟨C (1 / ((r : ℚ) + 1)) * (X ^ (r + 1) - ∑ i ∈ range r, C ((r + 1).choose i : ℚ) * F i), ?_, ?_⟩
    · refine (natDegree_C_mul_le _ _).trans ?_
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
      have hi' : i < r := mem_range.mp hi
      exact (natDegree_C_mul_le _ _).trans ((hF i hi').1.trans (by omega))
    · intro x
      have hr : (r : ℚ) + 1 ≠ 0 := by positivity
      have key : ∀ i ∈ range r, (F i).eval (x + 1) - (F i).eval x = x ^ i := fun i hi => (hF i (mem_range.mp hi)).2 x
      simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_finset_sum]
      have hsum : ∑ i ∈ range r, ((r + 1).choose i : ℚ) * (F i).eval (x + 1)
          - ∑ i ∈ range r, ((r + 1).choose i : ℚ) * (F i).eval x
          = ∑ i ∈ range r, ((r + 1).choose i : ℚ) * x ^ i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [← mul_sub, key i hi]
      have hbin : (x + 1) ^ (r + 1) = ∑ i ∈ range (r + 2), ((r + 1).choose i : ℚ) * x ^ i := by
        rw [add_pow]; refine Finset.sum_congr rfl (fun i _ => ?_); simp [mul_comm]
      rw [sum_range_succ, sum_range_succ] at hbin
      have hc1 : ((r + 1).choose (r + 1) : ℚ) = 1 := by simp
      have hc2 : ((r + 1).choose r : ℚ) = (r : ℚ) + 1 := by simp [Nat.choose_succ_self_right]
      rw [hc1, hc2] at hbin
      field_simp
      linear_combination hbin - hsum

/-- Antidifference of a polynomial of degree `≤ d` has degree `≤ d+1`. -/
lemma antidiff_poly (d : ℕ) (Q : ℚ[X]) (hQ : Q.natDegree ≤ d) :
    ∃ P : ℚ[X], P.natDegree ≤ d + 1 ∧ ∀ x : ℚ, P.eval (x + 1) - P.eval x = Q.eval x := by
  choose F hF1 hF2 using antidiff_pow
  refine ⟨∑ r ∈ range (d + 1), C (Q.coeff r) * F r, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ (fun r hr => ?_)
    exact (natDegree_C_mul_le _ _).trans ((hF1 r).trans (by have := mem_range.mp hr; omega))
  · intro x
    have hQ' : Q = ∑ r ∈ range (d + 1), C (Q.coeff r) * X ^ r := by
      conv_lhs => rw [Q.as_sum_range' (d + 1) (by omega)]
      simp [C_mul_X_pow_eq_monomial]
    conv_rhs => rw [hQ']
    simp only [eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← mul_sub, hF2 r x]

/-- One-variable bridge: a `DegLE d` function on `ℤ` is a rational polynomial of `natDegree ≤ d`. -/
theorem degLE_int_poly : ∀ (d : ℕ) (f : ℤ → ℤ), DegLE d f →
    ∃ P : ℚ[X], P.natDegree ≤ d ∧ ∀ j : ℤ, (f j : ℚ) = P.eval (j : ℚ) := by
  intro d
  induction d with
  | zero =>
    intro f hf
    exact ⟨C (f 0 : ℚ), by simp, fun j => by simp [hf j 0]⟩
  | succ d ih =>
    intro f hf
    obtain ⟨Q, hQ, hQe⟩ := ih (fun x => f (x + 1) - f x) (hf 1)
    obtain ⟨P, hP, hPe⟩ := antidiff_poly d Q hQ
    -- g = f - P is invariant under j ↦ j+1
    have hstep : ∀ j : ℤ, ((f (j + 1) : ℚ) - P.eval ((j + 1 : ℤ) : ℚ)) = (f j : ℚ) - P.eval (j : ℚ) := by
      intro j
      have h1 := hQe j
      have h2 := hPe (j : ℚ)
      push_cast at h1 h2 ⊢
      linarith
    have hconst : ∀ j : ℤ, (f j : ℚ) - P.eval (j : ℚ) = (f 0 : ℚ) - P.eval 0 := by
      intro j
      induction j using Int.induction_on with
      | zero => simp
      | succ i ih' => rw [← ih']; have := hstep (i : ℤ); push_cast at this ⊢; linarith
      | pred i ih' =>
        have := hstep (-(i : ℤ) - 1)
        have e : (-(i : ℤ) - 1 + 1) = -(i : ℤ) := by ring
        rw [e] at this
        rw [← ih']; push_cast at this ⊢; linarith
    refine ⟨P + C ((f 0 : ℚ) - P.eval 0), ?_, fun j => ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le hP ?_)
      simp
    · simp only [eval_add, eval_C]; have := hconst j; linarith

/-- **Lemma 2.2 (one-parameter form).** For every word `L` there is a rational polynomial `P`
of `natDegree ≤ |L|` with `ε(D_L e^{jω}) = P(j)` for all `j ∈ ℤ`. -/
theorem hilbert_poly {m : ℕ} (L : List (Fin m)) :
    ∃ P : ℚ[X], P.natDegree ≤ L.length ∧ ∀ j : ℤ, (augD L (j • omegaC) : ℚ) = P.eval (j : ℚ) := by
  have h := DegLE.comp_affine L.length (augD_degLE L) (zmultiplesHom (Lat m) omegaC) 0
  simp only [add_zero] at h
  obtain ⟨P, hP, hPe⟩ := degLE_int_poly _ _ h
  exact ⟨P, hP, fun j => by simpa using hPe j⟩

/-- **Anchor at `j = -1` (algebraic).** If the word ends in the long node, the polynomial of
`hilbert_poly` vanishes at `-1`. -/
theorem hilbert_poly_anchor {m : ℕ} (L : List (Fin m)) (i : Fin m) (hi : i.val + 1 = m) :
    ∃ P : ℚ[X], P.natDegree ≤ (L ++ [i]).length ∧ P.eval (-1 : ℚ) = 0 ∧
      ∀ j : ℤ, (augD (L ++ [i]) (j • omegaC) : ℚ) = P.eval (j : ℚ) := by
  obtain ⟨P, hP, hPe⟩ := hilbert_poly (L ++ [i])
  refine ⟨P, hP, ?_, hPe⟩
  have h1 := hPe (-1)
  have h2 : augD (L ++ [i]) ((-1 : ℤ) • omegaC) = 0 := by
    have : ((-1 : ℤ) • (omegaC : Lat m)) = -omegaC := by simp
    rw [this]; unfold augD; rw [Dword_anchor_vanish L i hi]; simp
  rw [h2] at h1
  simpa using h1.symm

end DM3LG
