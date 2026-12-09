import LGBraid

/-!
# LGBraidC — type C Coxeter relations for the Demazure operators `D_i`

Nodes `i : Fin m` (standard labelling, long node last).  We prove:
* commutation for non-adjacent nodes,
* the length-3 braid relation at ordinary adjacent nodes,
* the length-4 relation at the terminal double bond.
-/
namespace DM3LG
open RankOne

variable {m : ℕ}

lemma alphaC_apply_self (i : Fin m) : alphaC i i = if i.val + 1 = m then 2 else 1 := by
  simp [alphaC]

/-- coordinates of `α_j` vanish below `j`. -/
lemma alphaC_apply_of_lt (i j : Fin m) (h : i.val < j.val) : alphaC j i = 0 := by
  have hne : i ≠ j := fun e => by subst e; omega
  have h2 : ¬ i.val = j.val + 1 := by omega
  simp [alphaC, hne, h2]

lemma indepC (i j : Fin m) (hij : i.val < j.val) :
    ∀ x y : ℕ, x • alphaC i + y • alphaC j = 0 → x = 0 ∧ y = 0 := by
  intro x y h
  have hji : alphaC j i = 0 := alphaC_apply_of_lt i j hij
  have h1 : x • alphaC i i + y • alphaC j i = 0 := by
    have := congrFun h i; simpa only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] using this
  have hx : x = 0 := by
    rw [hji, smul_zero, add_zero, alphaC_apply_self] at h1
    split_ifs at h1 <;> simp at h1 <;> omega
  subst hx
  have h2 : (0 : ℕ) • alphaC i j + y • alphaC j j = 0 := by
    have := congrFun h j; simpa only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] using this
  refine ⟨rfl, ?_⟩
  rw [zero_smul, zero_add, alphaC_apply_self] at h2
  split_ifs at h2 <;> simp at h2 <;> omega

lemma cC_alphaC_nonadj (i j : Fin m) (h : i.val + 1 < j.val) : cC i (alphaC j) = 0 := by
  have hne : i ≠ j := fun e => by subst e; omega
  have h1 : alphaC j i = 0 := alphaC_apply_of_lt i j (by omega)
  have h2 : (⟨i.val + 1, by omega⟩ : Fin m).val < j.val := by simp; omega
  rw [cC_apply_short i (by omega)]
  have h3 : alphaC j ⟨i.val + 1, by omega⟩ = 0 := alphaC_apply_of_lt _ j h2
  rw [h1, h3]; simp

lemma cC_alphaC_nonadj' (i j : Fin m) (h : i.val + 1 < j.val) : cC j (alphaC i) = 0 := by
  have hj : ¬ j.val + 1 < m ∨ j.val + 1 < m := by tauto
  by_cases hjs : j.val + 1 < m
  · rw [cC_apply_short j hjs]
    have e1 : alphaC i j = 0 := by
      have hne : j ≠ i := fun e => by subst e; omega
      have h2 : ¬ j.val = i.val + 1 := by omega
      simp [alphaC, hne, h2]
    have e2 : alphaC i ⟨j.val + 1, hjs⟩ = 0 := by
      have hne : (⟨j.val + 1, hjs⟩ : Fin m) ≠ i := fun e => by
        have := congrArg Fin.val e; simp at this; omega
      have h2 : ¬ j.val + 1 = i.val + 1 := by omega
      have hne' : ¬ j = i := fun e => by subst e; omega
      have hv : ¬ j.val = i.val := by omega
      simp [alphaC, hne, h2, hne', hv]
    rw [e1, e2]; simp
  · rw [cC_apply_last j hjs]
    have hne : j ≠ i := fun e => by subst e; omega
    have h2 : ¬ j.val = i.val + 1 := by omega
    simp [alphaC, hne, h2]

lemma cC_adj_ord (i j : Fin m) (hj : j.val = i.val + 1) (hjs : j.val + 1 < m) :
    cC i (alphaC j) = -1 ∧ cC j (alphaC i) = -1 := by
  have hi : i.val + 1 < m := by omega
  have hjeq : (⟨i.val + 1, hi⟩ : Fin m) = j := Fin.ext hj.symm
  constructor
  · rw [cC_apply_short i hi, hjeq]
    have hne : i ≠ j := fun e => by subst e; omega
    have e1 : alphaC j i = 0 := alphaC_apply_of_lt i j (by omega)
    have hm : ¬ j.val + 1 = m := by omega
    rw [e1]; simp [alphaC, hm]
  · rw [cC_apply_short j hjs]
    have hne : j ≠ i := fun e => by subst e; omega
    have hne2 : (⟨j.val + 1, hjs⟩ : Fin m) ≠ i := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    have him : ¬ i.val + 1 = m := by omega
    have e2 : alphaC i ⟨j.val + 1, hjs⟩ = 0 := by
      have h2 : ¬ j.val + 1 = i.val + 1 := by omega
      have hne' : ¬ j = i := hne
      have hv : ¬ j.val = i.val := by omega
      simp [alphaC, hne2, h2, hne', hv]
    have e1 : alphaC i j = -1 := by simp [alphaC, hne, hj]
    rw [e1, e2]; simp

lemma cC_dbl (i j : Fin m) (hj : j.val = i.val + 1) (hjl : j.val + 1 = m) :
    cC i (alphaC j) = -2 ∧ cC j (alphaC i) = -1 := by
  have hi : i.val + 1 < m := by omega
  have hjeq : (⟨i.val + 1, hi⟩ : Fin m) = j := Fin.ext hj.symm
  have hnl : ¬ j.val + 1 < m := by omega
  constructor
  · rw [cC_apply_short i hi, hjeq]
    have e1 : alphaC j i = 0 := alphaC_apply_of_lt i j (by omega)
    rw [e1]; simp [alphaC, hjl]
  · rw [cC_apply_last j hnl]
    have hne : j ≠ i := fun e => by subst e; omega
    simp [alphaC, hne, hj]

/-- Commutation of `D_i`, `D_j` at non-adjacent nodes. -/
theorem D_comm_C (i j : Fin m) (h : i.val + 1 < j.val) (f : Lau m) :
    Dsimple i (Dsimple j f) = Dsimple j (Dsimple i f) :=
  RankOne.D_comm (simpleRO i) (simpleRO j) (alphaC_ne_zero i) (alphaC_ne_zero j)
    (indepC i j (by omega)) (cC_alphaC_nonadj i j h) (cC_alphaC_nonadj' i j h) f

/-- Length-3 braid relation at ordinary adjacent nodes `j = i+1`. -/
theorem D_braid3_C (i j : Fin m) (hj : j.val = i.val + 1) (hjs : j.val + 1 < m) (f : Lau m) :
    Dsimple i (Dsimple j (Dsimple i f)) = Dsimple j (Dsimple i (Dsimple j f)) :=
  RankOne.D_braid3 (simpleRO i) (simpleRO j) (alphaC_ne_zero i) (alphaC_ne_zero j)
    (indepC i j (by omega)) (cC_adj_ord i j hj hjs).1 (cC_adj_ord i j hj hjs).2 f

/-- Length-4 relation at the terminal double bond (`j` the long node, `j = i+1`). -/
theorem D_braid4_C (i j : Fin m) (hj : j.val = i.val + 1) (hjl : j.val + 1 = m) (f : Lau m) :
    Dsimple i (Dsimple j (Dsimple i (Dsimple j f))) =
      Dsimple j (Dsimple i (Dsimple j (Dsimple i f))) :=
  RankOne.D_braid4 (simpleRO i) (simpleRO j) (alphaC_ne_zero i) (alphaC_ne_zero j)
    (indepC i j (by omega)) (cC_dbl i j hj hjl).1 (cC_dbl i j hj hjl).2 f

end DM3LG
