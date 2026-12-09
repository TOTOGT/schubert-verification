import LGBraidC
import LGDescent

/-!
# LGCoxeter — the Weyl group `W(C_m)` as a Mathlib `CoxeterSystem`, its action on weights,
modeled length versus Coxeter length, and the right-descent property.
-/
namespace DM3LG
open RankOne

variable {m : ℕ}

/-- The simple reflection `s_i` as a permutation of the weight lattice. -/
noncomputable def sigma (i : Fin m) : Equiv.Perm (Lat m) where
  toFun := (simpleRO i).sL
  invFun := (simpleRO i).sL
  left_inv := (simpleRO i).sL_sL
  right_inv := (simpleRO i).sL_sL

lemma sigma_apply (i : Fin m) (μ : Lat m) : sigma i μ = (simpleRO i).sL μ := rfl

lemma sigma_sq (i : Fin m) : sigma i * sigma i = 1 := by
  ext μ; simp [sigma_apply, (simpleRO i).sL_sL]

section pows
variable {G : Type*} [Group G]

lemma pow2_of_comm {a b : G} (ha : a * a = 1) (hb : b * b = 1) (h : a * b = b * a) :
    (a * b) ^ 2 = 1 := by
  rw [pow_two]
  calc a * b * (a * b) = a * (b * a) * b := by group
    _ = a * (a * b) * b := by rw [← h]
    _ = (a * a) * (b * b) := by group
    _ = 1 := by rw [ha, hb]; simp

lemma pow3_of_braid {a b : G} (ha : a * a = 1) (hb : b * b = 1) (h : a * b * a = b * a * b) :
    (a * b) ^ 3 = 1 := by
  calc (a * b) ^ 3 = (a * b * a) * (b * a * b) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (b * a * b) * (b * a * b) := by rw [h]
    _ = b * a * (b * b) * a * b := by group
    _ = 1 := by rw [hb]; calc b * a * 1 * a * b = b * (a * a) * b := by group
                  _ = 1 := by rw [ha]; simp [hb]

lemma pow4_of_braid {a b : G} (ha : a * a = 1) (hb : b * b = 1) (h : a * b * a * b = b * a * b * a) :
    (a * b) ^ 4 = 1 := by
  calc (a * b) ^ 4 = (a * b * a * b) * (a * b * a * b) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (a * b * a * b) * (b * a * b * a) := by rw [← h]
    _ = a * b * a * (b * b) * a * b * a := by group
    _ = 1 := by
      rw [hb]
      calc a * b * a * 1 * a * b * a = a * b * (a * a) * b * a := by group
        _ = 1 := by rw [ha]; calc a * b * 1 * b * a = a * (b * b) * a := by group
                      _ = 1 := by rw [hb]; simp [ha]

lemma pow_swap {a b : G} (n : ℕ) (h : (a * b) ^ n = 1) : (b * a) ^ n = 1 := by
  have : b * a = a⁻¹ * (a * b) * a⁻¹⁻¹ := by group
  rw [this, conj_pow, h]; group

end pows

lemma sig_comm (i j : Fin m) (h : i.val + 1 < j.val) : sigma i * sigma j = sigma j * sigma i := by
  refine Equiv.ext (fun μ => ?_)
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, sigma_apply]
  exact comm_lat (simpleRO i) (simpleRO j) (cC_alphaC_nonadj i j h) (cC_alphaC_nonadj' i j h) μ

lemma sig_braid3 (i j : Fin m) (hj : j.val = i.val + 1) (hjs : j.val + 1 < m) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j := by
  refine Equiv.ext (fun μ => ?_)
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, sigma_apply]
  exact braid3_lat (simpleRO i) (simpleRO j) (cC_adj_ord i j hj hjs).1 (cC_adj_ord i j hj hjs).2 μ

lemma sig_braid4 (i j : Fin m) (hj : j.val = i.val + 1) (hjl : j.val + 1 = m) :
    sigma i * sigma j * sigma i * sigma j = sigma j * sigma i * sigma j * sigma i := by
  refine Equiv.ext (fun μ => ?_)
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, sigma_apply]
  exact braid4_lat (simpleRO i) (simpleRO j) (cC_dbl i j hj hjl).1 (cC_dbl i j hj hjl).2 μ

lemma Bval (i j : Fin m) : (CoxeterMatrix.B m) i j =
    if i = j then 1 else
      (if (i.val = m - 1 ∧ j.val = m - 2) ∨ (j.val = m - 1 ∧ i.val = m - 2) then 4 else
        (if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2)) := by
  simp [CoxeterMatrix.B]

lemma sigma_rel (i j : Fin m) : (sigma i * sigma j) ^ ((CoxeterMatrix.B m) i j) = 1 := by
  rw [Bval]
  by_cases hij : i = j
  · subst hij; simp [sigma_sq]
  · rw [if_neg hij]
    have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
    by_cases h4 : (i.val = m - 1 ∧ j.val = m - 2) ∨ (j.val = m - 1 ∧ i.val = m - 2)
    · rw [if_pos h4]
      rcases h4 with ⟨hi, hj⟩ | ⟨hj, hi⟩
      · have : (sigma j * sigma i) ^ 4 = 1 :=
          pow4_of_braid (sigma_sq j) (sigma_sq i) (sig_braid4 j i (by omega) (by omega))
        exact pow_swap 4 this
      · exact pow4_of_braid (sigma_sq i) (sigma_sq j) (sig_braid4 i j (by omega) (by omega))
    · rw [if_neg h4]
      by_cases h3 : j.val + 1 = i.val ∨ i.val + 1 = j.val
      · rw [if_pos h3]
        rcases h3 with h | h
        · have : (sigma j * sigma i) ^ 3 = 1 :=
            pow3_of_braid (sigma_sq j) (sigma_sq i) (sig_braid3 j i (by omega) (by omega))
          exact pow_swap 3 this
        · exact pow3_of_braid (sigma_sq i) (sigma_sq j) (sig_braid3 i j (by omega) (by omega))
      · rw [if_neg h3]
        rcases (show i.val + 1 < j.val ∨ j.val + 1 < i.val by omega) with h | h
        · exact pow2_of_comm (sigma_sq i) (sigma_sq j) (sig_comm i j h)
        · have : (sigma j * sigma i) ^ 2 = 1 :=
            pow2_of_comm (sigma_sq j) (sigma_sq i) (sig_comm j i h)
          exact pow_swap 2 this

lemma sigma_liftable : (CoxeterMatrix.B m).IsLiftable (sigma : Fin m → Equiv.Perm (Lat m)) :=
  fun i j => sigma_rel i j

/-- The Weyl group of type `C_m` (= `B_m` as a Coxeter group). -/
abbrev WC (m : ℕ) := (CoxeterMatrix.B m).Group

/-- Its Coxeter system. -/
noncomputable abbrev csC (m : ℕ) : CoxeterSystem (CoxeterMatrix.B m) (WC m) :=
  (CoxeterMatrix.B m).toCoxeterSystem

/-- The reflection representation on the weight lattice. -/
noncomputable def rho : WC m →* Equiv.Perm (Lat m) :=
  (csC m).lift ⟨sigma, sigma_liftable⟩

lemma rho_simple (i : Fin m) : rho ((csC m).simple i) = sigma i :=
  (csC m).lift_apply_simple sigma_liftable i

lemma rho_wordProd (L : List (Fin m)) (μ : Lat m) :
    rho ((csC m).wordProd L) μ = wordAct L μ := by
  induction L with
  | nil => simp [wordAct]
  | cons i L ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, rho_simple, Equiv.Perm.mul_apply, ih]
    rfl

/-! ### Modeled length `nu` versus Coxeter length -/

lemma sL_short_formula (i : Fin m) (h : i.val + 1 < m) (μ : Lat m) (j : Fin m) :
    (simpleRO i).sL μ j =
      if j = i then μ ⟨i.val + 1, h⟩ else if j.val = i.val + 1 then μ i else μ j := by
  have hc : cC i μ = μ i - μ ⟨i.val + 1, h⟩ := cC_apply_short i h μ
  have hm : ¬ i.val + 1 = m := h.ne
  simp only [RankOne.sL_apply, simpleRO]
  show (μ - cC i μ • alphaC i) j = _
  rw [hc]
  by_cases hj : j = i
  · subst hj; simp [alphaC, hm]
  · by_cases hj2 : j.val = i.val + 1
    · have : j = ⟨i.val + 1, h⟩ := Fin.ext hj2
      subst this
      have hne : ¬ (⟨i.val + 1, h⟩ : Fin m) = i := hj
      simp [alphaC, hne, hm]
    · simp [alphaC, hj, hj2]

lemma sL_last_formula (i : Fin m) (h : ¬ i.val + 1 < m) (μ : Lat m) (j : Fin m) :
    (simpleRO i).sL μ j = if j = i then - μ i else μ j := by
  have hc : cC i μ = μ i := cC_apply_last i h μ
  have hm : i.val + 1 = m := by omega
  simp only [RankOne.sL_apply, simpleRO]
  show (μ - cC i μ • alphaC i) j = _
  rw [hc]
  by_cases hj : j = i
  · subst hj; simp [alphaC, hm]; ring
  · have : ¬ j.val = i.val + 1 := by have := j.isLt; omega
    simp [alphaC, hj, this]

lemma signVec_sL_gen {μ : Lat m} (hs : SignVec μ) (i : Fin m) : SignVec ((simpleRO i).sL μ) := by
  intro j
  by_cases h : i.val + 1 < m
  · rw [sL_short_formula i h μ j]; split_ifs
    · exact hs _
    · exact hs _
    · exact hs _
  · rw [sL_last_formula i h μ j]; split_ifs
    · rcases hs i with h1 | h1 <;> simp [h1]
    · exact hs _

lemma nu_sL_le {μ : Lat m} (hs : SignVec μ) (i : Fin m) :
    nu ((simpleRO i).sL μ) ≤ nu μ + 1 := by
  rcases lt_trichotomy ((simpleRO i).c μ) 0 with hc | hc | hc
  · have := nu_sL hs i hc; omega
  · have : (simpleRO i).sL μ = μ := by rw [RankOne.sL_apply, hc]; simp
    rw [this]; omega
  · have hs' := signVec_sL_gen hs i
    have hc' : cC i ((simpleRO i).sL μ) < 0 := by
      have : cC i ((simpleRO i).sL μ) = - cC i μ := (simpleRO i).c_sL μ
      have h2 : cC i μ = (simpleRO i).c μ := rfl
      omega
    have := nu_sL hs' i hc'
    rw [(simpleRO i).sL_sL] at this; omega

lemma wordAct_bound (L : List (Fin m)) :
    SignVec (wordAct L omegaC) ∧ nu (wordAct L omegaC) ≤ L.length := by
  induction L with
  | nil => exact ⟨signVec_omega, by simp [wordAct, nu_omega]⟩
  | cons i L ih =>
    refine ⟨signVec_sL_gen ih.1 i, ?_⟩
    have := nu_sL_le ih.1 i
    simp only [wordAct, List.length_cons]
    push_cast; omega

/-- Lower bound: any `w` carrying `ω` to `μ` has Coxeter length at least `nu μ`. -/
theorem nu_le_length (w : WC m) : nu (rho w omegaC) ≤ (csC m).length w := by
  obtain ⟨L, hL, rfl⟩ := (csC m).exists_isReduced w
  rw [rho_wordProd, hL.eq]
  exact (wordAct_bound L).2

/-- `w` is a minimal-length representative of the coset sending `ω` to `μ`. -/
def IsMinRep (w : WC m) (μ : Lat m) : Prop :=
  rho w omegaC = μ ∧ (((csC m).length w : ℕ) : ℤ) = nu μ

/-- Every weight in the orbit has a minimal representative of Coxeter length `nu μ`
(so the modeled length `nu` equals the genuine Coxeter length of the minimal representative). -/
theorem exists_minRep {μ : Lat m} (hs : SignVec μ) : ∃ w : WC m, IsMinRep w μ := by
  by_cases hne : μ = omegaC
  · subst hne
    refine ⟨1, ?_, ?_⟩
    · simp
    · simp [nu_omega]
  · obtain ⟨L, i, hi, hw, hl⟩ := descent_word (nu μ).toNat μ hs hne (by have := nu_nonneg μ; omega)
    have h0 := nu_nonneg μ
    refine ⟨(csC m).wordProd (L ++ [i]), ?_, ?_⟩
    · rw [rho_wordProd, hw]
    · have hle : (csC m).length ((csC m).wordProd (L ++ [i])) ≤ (L ++ [i]).length :=
        (csC m).length_wordProd_le _
      have hge := nu_le_length ((csC m).wordProd (L ++ [i]))
      rw [rho_wordProd, hw] at hge
      omega

/-- Minimal representatives have the long node as their only possible right descent. -/
theorem minRep_rightDescent_long {μ : Lat m} {w : WC m} (hw : IsMinRep w μ) {i : Fin m}
    (hd : (csC m).IsRightDescent w i) : i.val + 1 = m := by
  by_contra hl
  have h : i.val + 1 < m := by have := i.isLt; omega
  have hfix : sigma i omegaC = omegaC := by
    rw [sigma_apply, RankOne.sL_apply]
    have : (simpleRO i).c omegaC = 0 := cC_omega_other i h
    rw [this]; simp
  have h1 : rho (w * (csC m).simple i) omegaC = μ := by
    rw [map_mul, rho_simple, Equiv.Perm.mul_apply, hfix]; exact hw.1
  have h2 := nu_le_length (w * (csC m).simple i)
  rw [h1] at h2
  have h3 : (csC m).length (w * (csC m).simple i) < (csC m).length w := hd
  have h4 := hw.2
  omega

/-- A reduced word's last letter is a right descent. -/
lemma isRightDescent_of_reduced {L : List (Fin m)} {i : Fin m} (hL : (csC m).IsReduced (L ++ [i])) :
    (csC m).IsRightDescent ((csC m).wordProd (L ++ [i])) i := by
  unfold CoxeterSystem.IsRightDescent
  rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil,
    mul_assoc, mul_one, CoxeterSystem.simple_mul_simple_self, mul_one]
  have h1 := (csC m).length_wordProd_le L
  have h2 := hL.eq
  rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, mul_one] at h2
  simp only [List.length_append, List.length_singleton] at h2
  omega

/-- **Right-descent anchor, independent of the reduced expression.**
For every nonempty diagram (sign vector `μ ≠ ω`), every minimal representative `w` and
every reduced word `L` of `w`, `D_L e^{-ω} = 0`. -/
theorem anchor_all_reduced {μ : Lat m} (hne : μ ≠ omegaC) {w : WC m} (hw : IsMinRep w μ)
    {L : List (Fin m)} (hL : (csC m).IsReduced L) (hLw : (csC m).wordProd L = w) :
    Dword L (eM (-omegaC)) = 0 := by
  rcases List.eq_nil_or_concat L with h | ⟨L', i, hLe⟩
  · subst h
    exfalso
    rw [CoxeterSystem.wordProd_nil] at hLw
    have := hw.1; rw [← hLw] at this; simp at this; exact hne this.symm
  · rw [List.concat_eq_append] at hLe
    subst hLe
    subst hLw
    have hd := isRightDescent_of_reduced hL
    exact Dword_anchor_vanish L' i (minRep_rightDescent_long hw hd)

end DM3LG
