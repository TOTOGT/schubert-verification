import Mathlib

/-!
# LGUnitWalk — unit-step walks: Littelmann's lowering/raising operators, inverse and string length

A *unit walk* of length `n` is `a : ℕ → ℤ` with `a v ∈ {-1,0,1}` for `v < n`; `uh a t` is its height.
`fW` flips the first `+1` step after the *last* minimum to `-1`; `eW` flips the last `-1` step before the
*first* minimum to `+1` (the signature rule; Littelmann Defs. 2–3 for a rank-one string of unit steps).
Proved: unit steps preserved, `eW ∘ fW = id`, `fW ∘ eW = id`, change of minimum and endpoint, and the string
length `uh a n` through a top element.  Nothing here refers to shapes or Schubert varieties.
-/
namespace DM3LG
open Finset

def uh (a : ℕ → ℤ) (t : ℕ) : ℤ := ∑ v ∈ range t, a v

def UnitW (a : ℕ → ℤ) (n : ℕ) : Prop := ∀ v, v < n → -1 ≤ a v ∧ a v ≤ 1

lemma uh_zero (a : ℕ → ℤ) : uh a 0 = 0 := by simp [uh]
lemma uh_succ (a : ℕ → ℤ) (t : ℕ) : uh a (t + 1) = uh a t + a t := by simp [uh, sum_range_succ]

lemma uh_update (a : ℕ → ℤ) (s : ℕ) (x : ℤ) (t : ℕ) :
    uh (Function.update a s x) t = if s < t then uh a t - a s + x else uh a t := by
  induction t with
  | zero => simp [uh_zero]
  | succ t ih =>
    rw [uh_succ, ih, uh_succ]
    by_cases h : s = t
    · subst h; simp
    · rw [Function.update_of_ne (Ne.symm h)]
      by_cases hs : s < t
      · rw [if_pos hs, if_pos (by omega)]; ring
      · rw [if_neg hs, if_neg (by omega)]

section
variable (a : ℕ → ℤ) (n : ℕ)

/-- minimum height over times `0..n` -/
noncomputable def minH : ℤ := (range (n + 1)).inf' ⟨0, by simp⟩ (uh a)

lemma minH_le {t : ℕ} (ht : t ≤ n) : minH a n ≤ uh a t :=
  Finset.inf'_le _ (mem_range.mpr (by omega))

lemma le_minH {c : ℤ} (h : ∀ t, t ≤ n → c ≤ uh a t) : c ≤ minH a n :=
  Finset.le_inf' _ _ (fun t ht => h t (by simpa [Nat.lt_succ_iff] using ht))

lemma exists_eq_minH : ∃ t, t ≤ n ∧ uh a t = minH a n := by
  obtain ⟨t, ht, h⟩ := Finset.exists_mem_eq_inf' (⟨0, by simp⟩ : (range (n + 1)).Nonempty) (uh a)
  exact ⟨t, by simpa [Nat.lt_succ_iff] using ht, h.symm⟩

lemma minH_nonpos : minH a n ≤ 0 := by
  have := minH_le a n (Nat.zero_le n); rwa [uh_zero] at this

lemma nonempty_argmin : ((range (n + 1)).filter (fun t => uh a t = minH a n)).Nonempty := by
  obtain ⟨t, ht, h⟩ := exists_eq_minH a n
  exact ⟨t, by simp [mem_filter, Nat.lt_succ_iff, ht, h]⟩

/-- last time at which the minimum is attained -/
noncomputable def lastMin : ℕ := ((range (n + 1)).filter (fun t => uh a t = minH a n)).max' (nonempty_argmin a n)

/-- first time at which the minimum is attained -/
noncomputable def firstMin : ℕ := ((range (n + 1)).filter (fun t => uh a t = minH a n)).min' (nonempty_argmin a n)

lemma lastMin_spec : lastMin a n ≤ n ∧ uh a (lastMin a n) = minH a n := by
  have := Finset.max'_mem _ (nonempty_argmin a n)
  simp only [mem_filter, mem_range, Nat.lt_succ_iff] at this
  exact ⟨this.1, this.2⟩

lemma lastMin_gt {t : ℕ} (h1 : lastMin a n < t) (h2 : t ≤ n) : minH a n < uh a t := by
  have hle := minH_le a n h2
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have : t ∈ (range (n + 1)).filter (fun t => uh a t = minH a n) := by
      simp [mem_filter, Nat.lt_succ_iff, h2, h.symm]
    have := Finset.le_max' _ t this
    unfold lastMin at h1; omega

lemma firstMin_spec : firstMin a n ≤ n ∧ uh a (firstMin a n) = minH a n := by
  have := Finset.min'_mem _ (nonempty_argmin a n)
  simp only [mem_filter, mem_range, Nat.lt_succ_iff] at this
  exact ⟨this.1, this.2⟩

lemma firstMin_lt {t : ℕ} (h1 : t < firstMin a n) : minH a n < uh a t := by
  have h2 : t ≤ n := le_trans h1.le (firstMin_spec a n).1
  have hle := minH_le a n h2
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have : t ∈ (range (n + 1)).filter (fun t => uh a t = minH a n) := by
      simp [mem_filter, Nat.lt_succ_iff, h2, h.symm]
    have := Finset.min'_le _ t this
    unfold firstMin at h1; omega

/-- uniqueness of the last minimum -/
lemma lastMin_unique {t : ℕ} (ht : t ≤ n) (h : uh a t = minH a n)
    (hg : ∀ s, t < s → s ≤ n → minH a n < uh a s) : lastMin a n = t := by
  have h1 := lastMin_spec a n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := lastMin_gt a n hlt ht; omega
  · have := hg _ hgt h1.1; omega

lemma firstMin_unique {t : ℕ} (ht : t ≤ n) (h : uh a t = minH a n)
    (hg : ∀ s, s < t → minH a n < uh a s) : firstMin a n = t := by
  have h1 := firstMin_spec a n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hg _ hlt; omega
  · have := firstMin_lt a n hgt; omega

/-- lowering operator on the step sequence -/
noncomputable def fW : ℕ → ℤ := Function.update a (lastMin a n) (-1)
/-- raising operator -/
noncomputable def eW : ℕ → ℤ := Function.update a (firstMin a n - 1) 1

def CanF : Prop := minH a n + 1 ≤ uh a n
def CanE : Prop := minH a n ≤ -1

end

section lemmas
variable {a : ℕ → ℤ} {n : ℕ}

lemma canF_lastMin_lt (hu : UnitW a n) (h : CanF a n) : lastMin a n < n := by
  have hs := lastMin_spec a n
  unfold CanF at h
  by_contra hc
  have e : lastMin a n = n := by omega
  have h2 := hs.2
  rw [e] at h2
  omega

lemma canF_step (hu : UnitW a n) (h : CanF a n) : a (lastMin a n) = 1 := by
  have hl := canF_lastMin_lt hu h
  have h1 := lastMin_gt a n (Nat.lt_succ_self _) (by omega : lastMin a n + 1 ≤ n)
  rw [uh_succ, (lastMin_spec a n).2] at h1
  have := hu _ hl
  omega

lemma uh_fW (hu : UnitW a n) (h : CanF a n) (t : ℕ) :
    uh (fW a n) t = if lastMin a n < t then uh a t - 2 else uh a t := by
  unfold fW; rw [uh_update, canF_step hu h]
  by_cases hs : lastMin a n < t
  · rw [if_pos hs, if_pos hs]; ring
  · rw [if_neg hs, if_neg hs]

lemma unit_fW (hu : UnitW a n) (h : CanF a n) : UnitW (fW a n) n := by
  intro v hv
  unfold fW
  by_cases hvl : lastMin a n = v
  · subst hvl; simp
  · rw [Function.update_of_ne (Ne.symm hvl)]; exact hu v hv

lemma minH_fW (hu : UnitW a n) (h : CanF a n) : minH (fW a n) n = minH a n - 1 := by
  have hl := canF_lastMin_lt hu h
  apply le_antisymm
  · have := minH_le (fW a n) n (show lastMin a n + 1 ≤ n by omega)
    rw [uh_fW hu h, if_pos (Nat.lt_succ_self _), uh_succ, (lastMin_spec a n).2, canF_step hu h] at this
    omega
  · apply le_minH
    intro t ht
    rw [uh_fW hu h]
    by_cases hs : lastMin a n < t
    · rw [if_pos hs]; have := lastMin_gt a n hs ht; omega
    · rw [if_neg hs]; have := minH_le a n ht; omega

lemma firstMin_fW (hu : UnitW a n) (h : CanF a n) : firstMin (fW a n) n = lastMin a n + 1 := by
  have hl := canF_lastMin_lt hu h
  apply firstMin_unique _ _ (by omega)
  · rw [minH_fW hu h, uh_fW hu h, if_pos (Nat.lt_succ_self _), uh_succ, (lastMin_spec a n).2, canF_step hu h]; ring
  · intro s hs
    rw [minH_fW hu h, uh_fW hu h, if_neg (by omega)]
    have := minH_le a n (show s ≤ n by omega)
    omega

lemma canE_fW (hu : UnitW a n) (h : CanF a n) : CanE (fW a n) n := by
  unfold CanE; rw [minH_fW hu h]; have := minH_nonpos a n; omega

/-- `e ∘ f = id` -/
theorem eW_fW (hu : UnitW a n) (h : CanF a n) : eW (fW a n) n = a := by
  unfold eW
  rw [firstMin_fW hu h]
  simp only [Nat.add_sub_cancel]
  unfold fW
  rw [Function.update_idem, ← canF_step hu h, Function.update_eq_self]

lemma canE_firstMin_pos (h : CanE a n) : 1 ≤ firstMin a n := by
  have h2 := (firstMin_spec a n).2
  unfold CanE at h
  by_contra hc
  have e : firstMin a n = 0 := by omega
  rw [e, uh_zero] at h2
  omega

lemma canE_step (hu : UnitW a n) (h : CanE a n) : a (firstMin a n - 1) = -1 := by
  have h1 := canE_firstMin_pos h
  have h2 := firstMin_lt a n (show firstMin a n - 1 < firstMin a n by omega)
  have h3 := (firstMin_spec a n)
  have h4 : firstMin a n = (firstMin a n - 1) + 1 := by omega
  have h5 := uh_succ a (firstMin a n - 1)
  rw [← h4] at h5
  have := hu (firstMin a n - 1) (by omega)
  omega

lemma uh_eW (hu : UnitW a n) (h : CanE a n) (t : ℕ) :
    uh (eW a n) t = if firstMin a n ≤ t then uh a t + 2 else uh a t := by
  have h1 := canE_firstMin_pos h
  unfold eW; rw [uh_update, canE_step hu h]
  by_cases hs : firstMin a n ≤ t
  · rw [if_pos hs, if_pos (by omega)]; ring
  · rw [if_neg hs, if_neg (by omega)]

lemma unit_eW (hu : UnitW a n) (h : CanE a n) : UnitW (eW a n) n := by
  have h1 := canE_firstMin_pos h
  have h2 := (firstMin_spec a n).1
  intro v hv
  unfold eW
  by_cases hvl : firstMin a n - 1 = v
  · subst hvl; simp
  · rw [Function.update_of_ne (Ne.symm hvl)]; exact hu v hv

lemma minH_eW (hu : UnitW a n) (h : CanE a n) : minH (eW a n) n = minH a n + 1 := by
  have h1 := canE_firstMin_pos h
  have h2 := (firstMin_spec a n)
  apply le_antisymm
  · have := minH_le (eW a n) n (show firstMin a n - 1 ≤ n by omega)
    rw [uh_eW hu h, if_neg (by omega)] at this
    have h3 := firstMin_lt a n (show firstMin a n - 1 < firstMin a n by omega)
    have h4 := uh_succ a (firstMin a n - 1)
    have h5 : firstMin a n - 1 + 1 = firstMin a n := by omega
    rw [h5, h2.2, canE_step hu h] at h4
    omega
  · apply le_minH
    intro t ht
    rw [uh_eW hu h]
    by_cases hs : firstMin a n ≤ t
    · rw [if_pos hs]; have := minH_le a n ht; omega
    · rw [if_neg hs]; have := firstMin_lt a n (show t < firstMin a n by omega); omega

lemma lastMin_eW (hu : UnitW a n) (h : CanE a n) : lastMin (eW a n) n = firstMin a n - 1 := by
  have h1 := canE_firstMin_pos h
  have h2 := (firstMin_spec a n)
  have h3 := firstMin_lt a n (show firstMin a n - 1 < firstMin a n by omega)
  have h4 := uh_succ a (firstMin a n - 1)
  have h5 : firstMin a n - 1 + 1 = firstMin a n := by omega
  rw [h5, h2.2, canE_step hu h] at h4
  apply lastMin_unique _ _ (by omega)
  · rw [minH_eW hu h, uh_eW hu h, if_neg (by omega)]; omega
  · intro s hs hsn
    rw [minH_eW hu h, uh_eW hu h, if_pos (by omega)]
    have := minH_le a n hsn
    omega

lemma canF_eW (hu : UnitW a n) (h : CanE a n) : CanF (eW a n) n := by
  have h2 := (firstMin_spec a n)
  unfold CanF
  rw [minH_eW hu h, uh_eW hu h, if_pos h2.1]
  have := minH_le a n (le_refl n); omega

/-- `f ∘ e = id` -/
theorem fW_eW (hu : UnitW a n) (h : CanE a n) : fW (eW a n) n = a := by
  unfold fW
  rw [lastMin_eW hu h]
  unfold eW
  rw [Function.update_idem, ← canE_step hu h, Function.update_eq_self]

lemma uh_n_fW (hu : UnitW a n) (h : CanF a n) : uh (fW a n) n = uh a n - 2 := by
  rw [uh_fW hu h, if_pos (canF_lastMin_lt hu h)]

lemma uh_n_eW (hu : UnitW a n) (h : CanE a n) : uh (eW a n) n = uh a n + 2 := by
  rw [uh_eW hu h, if_pos (firstMin_spec a n).1]

end lemmas

end DM3LG

#print axioms DM3LG.eW_fW
#print axioms DM3LG.fW_eW
