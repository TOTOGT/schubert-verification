import LGDemazure

/-!
# LGDescent — descent chains to the long node (Package 3, part 2)

For every sign vector `μ ≠ ω` (the weights `W·ω` of the Lagrangian Grassmannian) we exhibit a word
`L = [i₁,…,i_k]` of simple reflections with `s_{i₁}⋯s_{i_k} ω = μ`, `i_k` the long node, built by
repeatedly applying a simple reflection that strictly decreases `ν` (= the rows-sum `ell`).
Together with `Dword_anchor_vanish` this gives the algebraic vanishing for nonempty diagrams.
-/

namespace DM3LG
open Finset

variable {m : ℕ}

/-- Sign vectors: the weights `W·ω`. -/
def SignVec (μ : Lat m) : Prop := ∀ j, μ j = 1 ∨ μ j = -1

/-- Rows-sum measure `ν μ = Σ_{j : μ_j = -1} (m - j)`. -/
def nu (μ : Lat m) : ℤ := ∑ j : Fin m, if μ j = -1 then ((m : ℤ) - j) else 0

/-- Word action `s_{i₁} ⋯ s_{i_k} μ` (`i_k` applied first). -/
noncomputable def wordAct : List (Fin m) → Lat m → Lat m
  | [], μ => μ
  | i :: L, μ => (simpleRO i).sL (wordAct L μ)

lemma signVec_omega : SignVec (omegaC : Lat m) := fun _ => Or.inl rfl

lemma nu_omega : nu (omegaC : Lat m) = 0 := by simp [nu, omegaC]

/-- A descent exists at every sign vector other than `ω`. -/
lemma descent_exists {μ : Lat m} (hs : SignVec μ) (hne : μ ≠ omegaC) : ∃ i, cC i μ < 0 := by
  by_contra hcon
  push Not at hcon
  apply hne
  -- last coordinate is 1
  have hlast : ∀ j : Fin m, j.val + 1 = m → μ j = 1 := by
    intro j hj
    have := hcon j
    rw [cC_apply_last j (by omega)] at this
    rcases hs j with h | h <;> omega
  have key : ∀ k : ℕ, ∀ j : Fin m, m - 1 - j.val = k → μ j = 1 := by
    intro k
    induction k with
    | zero => intro j hj; exact hlast j (by omega)
    | succ k ih =>
      intro j hj
      have h : j.val + 1 < m := by omega
      have h1 := hcon j
      rw [cC_apply_short j h] at h1
      have h2 : μ ⟨j.val + 1, h⟩ = 1 := ih ⟨j.val + 1, h⟩ (by simp; omega)
      rcases hs j with h3 | h3 <;> omega
  funext j
  exact key _ j rfl

lemma sL_short {μ : Lat m} (hs : SignVec μ) (i : Fin m) (h : i.val + 1 < m) (hc : cC i μ < 0) :
    μ i = -1 ∧ μ ⟨i.val + 1, h⟩ = 1 ∧
    ∀ j, (simpleRO i).sL μ j = if j = i then 1 else if j.val = i.val + 1 then -1 else μ j := by
  rw [cC_apply_short i h] at hc
  have h1 := hs i
  have h2 := hs ⟨i.val + 1, h⟩
  have hi : μ i = -1 := by rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  have hi1 : μ ⟨i.val + 1, h⟩ = 1 := by rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  refine ⟨hi, hi1, fun j => ?_⟩
  have hcm : cC i μ = -2 := by rw [cC_apply_short i h, hi, hi1]; norm_num
  have hne : (⟨i.val + 1, h⟩ : Fin m) ≠ i := by simp [Fin.ext_iff]
  have hm : ¬ i.val + 1 = m := h.ne
  simp only [RankOne.sL_apply, simpleRO]
  show (μ - cC i μ • alphaC i) j = _
  rw [hcm]
  by_cases hj : j = i
  · subst hj; simp [alphaC, hm, hi]
  · by_cases hj2 : j.val = i.val + 1
    · have : j = ⟨i.val + 1, h⟩ := Fin.ext hj2
      subst this
      simp [alphaC, hne, hi1, hj2, hm]
    · simp [alphaC, hj, hj2]

lemma sL_last {μ : Lat m} (hs : SignVec μ) (i : Fin m) (h : ¬ i.val + 1 < m) (hc : cC i μ < 0) :
    μ i = -1 ∧ ∀ j, (simpleRO i).sL μ j = if j = i then 1 else μ j := by
  rw [cC_apply_last i h] at hc
  have hi : μ i = -1 := by rcases hs i with h1 | h1 <;> omega
  refine ⟨hi, fun j => ?_⟩
  have hm : i.val + 1 = m := by omega
  have hcm : cC i μ = -1 := by rw [cC_apply_last i h, hi]
  simp only [RankOne.sL_apply, simpleRO]
  show (μ - cC i μ • alphaC i) j = _
  rw [hcm]
  by_cases hj : j = i
  · subst hj; simp [alphaC, hm, hi]
  · have : ¬ j.val = i.val + 1 := by have := j.isLt; omega
    simp [alphaC, hj, this]

lemma signVec_sL {μ : Lat m} (hs : SignVec μ) (i : Fin m) (hc : cC i μ < 0) :
    SignVec ((simpleRO i).sL μ) := by
  intro j
  by_cases h : i.val + 1 < m
  · obtain ⟨_, _, hf⟩ := sL_short hs i h hc
    rw [hf j]; split_ifs
    · left; rfl
    · right; rfl
    · exact hs j
  · obtain ⟨_, hf⟩ := sL_last hs i h hc
    rw [hf j]; split_ifs
    · left; rfl
    · exact hs j

lemma nu_nonneg (μ : Lat m) : 0 ≤ nu μ := by
  unfold nu
  refine Finset.sum_nonneg (fun j _ => ?_)
  have := j.isLt
  split_ifs <;> omega

lemma nu_sL {μ : Lat m} (hs : SignVec μ) (i : Fin m) (hc : cC i μ < 0) :
    nu ((simpleRO i).sL μ) + 1 = nu μ := by
  by_cases h : i.val + 1 < m
  · obtain ⟨hi, hi1, hf⟩ := sL_short hs i h hc
    have hne : (⟨i.val + 1, h⟩ : Fin m) ≠ i := by simp [Fin.ext_iff]
    have pt : ∀ j : Fin m, (if μ j = -1 then ((m : ℤ) - j) else 0)
        = (if (simpleRO i).sL μ j = -1 then ((m : ℤ) - j) else 0)
          + (if j = i then ((m : ℤ) - i) else 0)
          - (if j = (⟨i.val + 1, h⟩ : Fin m) then ((m : ℤ) - (i.val + 1)) else 0) := by
      intro j
      rw [hf j]
      by_cases hj : j = i
      · subst hj; have hne' := hne.symm; simp [hi, hne']
      · by_cases hj2 : j.val = i.val + 1
        · have : j = ⟨i.val + 1, h⟩ := Fin.ext hj2
          subst this; simp [hi1, hj, hne.symm]
        · have : j ≠ (⟨i.val + 1, h⟩ : Fin m) := fun e => hj2 (by rw [e])
          simp [hj, hj2, this]
    unfold nu
    rw [Finset.sum_congr rfl (fun j _ => pt j), Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp
    ring
  · obtain ⟨hi, hf⟩ := sL_last hs i h hc
    have pt : ∀ j : Fin m, (if μ j = -1 then ((m : ℤ) - j) else 0)
        = (if (simpleRO i).sL μ j = -1 then ((m : ℤ) - j) else 0)
          + (if j = i then ((m : ℤ) - i) else 0) := by
      intro j
      rw [hf j]
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
    unfold nu
    rw [Finset.sum_congr rfl (fun j _ => pt j), Finset.sum_add_distrib]
    simp
    have : (m : ℤ) - i = 1 := by have := i.isLt; omega
    rw [this]

/-- Descent word to the long node. -/
theorem descent_word : ∀ (n : ℕ) (μ : Lat m), SignVec μ → μ ≠ omegaC → nu μ = n →
    ∃ L : List (Fin m), ∃ i : Fin m, i.val + 1 = m ∧ wordAct (L ++ [i]) omegaC = μ ∧
      ((L ++ [i]).length : ℤ) = nu μ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro μ hs hne hn
    obtain ⟨i, hi⟩ := descent_exists hs hne
    have hs' := signVec_sL hs i hi
    have hnu := nu_sL hs i hi
    have hμ : (simpleRO i).sL ((simpleRO i).sL μ) = μ := (simpleRO i).sL_sL μ
    by_cases he : (simpleRO i).sL μ = omegaC
    · -- μ = s_i ω, so i is the long node
      refine ⟨[], i, ?_, ?_, ?_⟩
      · by_contra hlast
        have h : i.val + 1 < m := by have := i.isLt; omega
        have h1 := cC_omega_other i h
        have hμ' : μ = (simpleRO i).sL omegaC := by rw [← he, hμ]
        have h2 : cC i μ = - cC i omegaC := by
          rw [hμ']; exact (simpleRO i).c_sL _
        omega
      · have hμ' : μ = (simpleRO i).sL omegaC := by rw [← he, hμ]
        simp only [List.nil_append, wordAct]
        exact hμ'.symm
      · have h0 : nu ((simpleRO i).sL μ) = 0 := by rw [he]; exact nu_omega
        simp only [List.nil_append, List.length_singleton]
        omega
    · have hlt : (nu ((simpleRO i).sL μ)).toNat < n := by
        have h0 := nu_nonneg ((simpleRO i).sL μ)
        omega
      obtain ⟨L, j, hj, hw, hl⟩ := ih _ hlt _ hs' he (by omega)
      refine ⟨i :: L, j, hj, ?_, ?_⟩
      · simp only [List.cons_append, wordAct, hw, hμ]
      · simp only [List.cons_append, List.length_cons]
        push_cast; omega

/-- **Algebraic vanishing for every nonempty diagram:** for every sign vector `μ ≠ ω`
there is a word `L'` with `s_{L'} ω = μ`, ending in the long node, hence
`D_{L'} e^{-ω} = 0`. -/
theorem vanish_of_descent_word {μ : Lat m} (hs : SignVec μ) (hne : μ ≠ omegaC) :
    ∃ L : List (Fin m), wordAct L omegaC = μ ∧ Dword L (eM (-omegaC)) = 0 := by
  obtain ⟨L, i, hi, hw, _⟩ := descent_word (nu μ).toNat μ hs hne (by have := nu_nonneg μ; omega)
  exact ⟨L ++ [i], hw, Dword_anchor_vanish L i hi⟩

end DM3LG
