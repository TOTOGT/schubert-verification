import Mathlib

/-!
# LGDemazure — Demazure operators on the integral group algebra of a weight lattice

Package 1 of the Schubert / Lagrangian-Grassmannian project (dm3-lab).
Generic rank-one datum `(α, c)` with `c α = 2`, then the type C simple roots.
-/

namespace DM3LG
open Finset AddMonoidAlgebra

/-- Weight lattice (coordinates in the ε-basis). -/
abbrev Lat (m : ℕ) := Fin m → ℤ
/-- Integral group algebra `ℤ[Lat m]`. -/
abbrev Lau (m : ℕ) := AddMonoidAlgebra ℤ (Lat m)

variable {m : ℕ}

/-- The formal exponential `e^μ`. -/
noncomputable def eM (μ : Lat m) : Lau m := single μ 1

lemma eM_add (a b : Lat m) : eM (a + b) = eM a * eM b := by
  simp [eM, single_mul_single]

lemma eM_zero : eM (0 : Lat m) = 1 := by
  simp [eM, AddMonoidAlgebra.one_def]

lemma eM_nsmul (k : ℕ) (a : Lat m) : eM (k • a) = eM a ^ k := by
  induction k with
  | zero => simp [eM_zero]
  | succ k ih => rw [succ_nsmul, eM_add, ih, pow_succ]

lemma eM_mul_neg (a : Lat m) : eM a * eM (-a) = 1 := by
  rw [← eM_add]; simp [eM_zero]

/-- A rank-one datum: a root `α` and the coroot functional `c = ⟨·, α^∨⟩`, `⟨α, α^∨⟩ = 2`. -/
structure RankOne (m : ℕ) where
  α : Lat m
  c : Lat m →+ ℤ
  h : c α = 2

namespace RankOne
variable (R : RankOne m)

/-- The reflection `s μ = μ - ⟨μ, α^∨⟩ α`, additive. -/
def sL : Lat m →+ Lat m where
  toFun μ := μ - R.c μ • R.α
  map_zero' := by simp
  map_add' a b := by simp [add_smul]; abel

lemma sL_apply (μ : Lat m) : R.sL μ = μ - R.c μ • R.α := rfl

lemma c_sL (μ : Lat m) : R.c (R.sL μ) = - R.c μ := by
  rw [sL_apply, map_sub, map_zsmul, R.h]; simp [smul_eq_mul]; ring

lemma sL_sL (μ : Lat m) : R.sL (R.sL μ) = μ := by
  rw [R.sL_apply (R.sL μ), R.c_sL, R.sL_apply]; module

/-- Demazure operator on a monomial: the string formula, in the two sign cases
(`n ≥ 0`, and `n < 0`, of which `n = -1` gives the empty sum). -/
noncomputable def Dm (μ : Lat m) : Lau m :=
  if 0 ≤ R.c μ then ∑ k ∈ range ((R.c μ).toNat + 1), eM (μ - k • R.α)
  else - ∑ k ∈ range ((-R.c μ - 1).toNat), eM (μ + (k + 1) • R.α)

/-- Case `n ≥ 0`: `D e^μ = e^μ + e^{μ-α} + ⋯ + e^{μ-nα}`. -/
lemma Dm_nonneg (μ : Lat m) (h : 0 ≤ R.c μ) :
    R.Dm μ = ∑ k ∈ range ((R.c μ).toNat + 1), eM (μ - k • R.α) := by
  simp [Dm, h]

/-- Case `n = -1`: `D e^μ = 0`. -/
lemma Dm_neg_one (μ : Lat m) (h : R.c μ = -1) : R.Dm μ = 0 := by
  simp [Dm, h]

/-- Case `n ≤ -2`: `D e^μ = -(e^{μ+α} + ⋯ + e^{μ+(-n-1)α})`. -/
lemma Dm_le_neg_two (μ : Lat m) (h : R.c μ ≤ -2) :
    R.Dm μ = - ∑ k ∈ range ((-R.c μ - 1).toNat), eM (μ + (k + 1) • R.α) := by
  have : ¬ (0 ≤ R.c μ) := by omega
  simp [Dm, this]

lemma tele_geom {A : Type*} [CommRing A] (u v : A) (huv : u * v = 1) (N : ℕ) :
    (1 - u) * ∑ k ∈ range N, v ^ (k + 1) = v ^ N - 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    linear_combination (-(v ^ n)) * huv

/-- Core identity on monomials: `(1 - e^{-α}) D e^μ = e^μ - e^{-α} e^{sμ}`. -/
theorem Dm_dd (μ : Lat m) :
    (1 - eM (-R.α)) * R.Dm μ = eM μ - eM (-R.α) * eM (R.sL μ) := by
  set u : Lau m := eM (-R.α) with hu
  set v : Lau m := eM R.α with hv
  have huv : u * v = 1 := by rw [hu, hv, mul_comm]; exact eM_mul_neg _
  have hpow : ∀ k : ℕ, eM (μ - k • R.α) = eM μ * u ^ k := by
    intro k
    have : μ - k • R.α = μ + k • (-R.α) := by simp [smul_neg, sub_eq_add_neg]
    rw [this, eM_add, eM_nsmul]
  by_cases h : 0 ≤ R.c μ
  · rw [Dm_nonneg R μ h]
    simp_rw [hpow]
    rw [← Finset.mul_sum]
    have geom := mul_neg_geom_sum u ((R.c μ).toNat + 1)
    have hs : eM (R.sL μ) = eM μ * u ^ ((R.c μ).toNat) := by
      rw [← hpow, sL_apply]
      congr 1
      rw [← natCast_zsmul, Int.toNat_of_nonneg h]
    rw [hs]
    linear_combination (eM μ) * geom
  · have h' : R.c μ < 0 := not_le.mp h
    set N := (-R.c μ - 1).toNat with hN
    have hc : R.c μ = -((N + 1 : ℕ) : ℤ) := by rw [hN]; omega
    have hpow2 : ∀ k : ℕ, eM (μ + (k + 1) • R.α) = eM μ * v ^ (k + 1) := by
      intro k; rw [eM_add, eM_nsmul]
    have hs : eM (R.sL μ) = eM μ * v ^ (N + 1) := by
      rw [← hpow2 N]
      congr 1
      rw [sL_apply, hc, neg_smul, sub_neg_eq_add, natCast_zsmul]
    rw [Dm, if_neg h, ← hN]
    simp_rw [hpow2]
    rw [← Finset.mul_sum, hs]
    have tele := tele_geom u v huv N
    linear_combination (-(eM μ)) * tele + (eM μ * v ^ N) * huv

/-- The reflection as a ring automorphism-candidate of `ℤ[Lat m]`: `e^μ ↦ e^{sμ}`. -/
noncomputable def sA : Lau m →ₐ[ℤ] Lau m :=
  AddMonoidAlgebra.lift ℤ (Lau m) (Lat m)
    { toFun := fun x => eM (R.sL x.toAdd)
      map_one' := by simp [eM_zero]
      map_mul' := fun x y => by simp [eM_add] }

lemma sA_single (μ : Lat m) (a : ℤ) : R.sA (single μ a) = single (R.sL μ) a := by
  simp [sA, eM]

lemma sA_eM (μ : Lat m) : R.sA (eM μ) = eM (R.sL μ) := by
  simp [eM, sA_single]

/-- Linear extension of the monomial formula. -/
noncomputable def D : Lau m →ₗ[ℤ] Lau m :=
  (Finsupp.linearCombination ℤ R.Dm) ∘ₗ (coeffLinearEquiv ℤ : Lau m ≃ₗ[ℤ] (Lat m →₀ ℤ)).toLinearMap

lemma D_single (μ : Lat m) (a : ℤ) : R.D (single μ a) = a • R.Dm μ := by
  have h : (coeffLinearEquiv ℤ : Lau m ≃ₗ[ℤ] (Lat m →₀ ℤ)) (single μ a) = Finsupp.single μ a := rfl
  show (Finsupp.linearCombination ℤ R.Dm) ((coeffLinearEquiv ℤ : Lau m ≃ₗ[ℤ] (Lat m →₀ ℤ)) (single μ a)) = _
  rw [h, Finsupp.linearCombination_single]

lemma D_eM (μ : Lat m) : R.D (eM μ) = R.Dm μ := by
  simp [eM, D_single]

/-- Denominator-free divided-difference identity, for all `f`. -/
theorem D_dd (f : Lau m) :
    (1 - eM (-R.α)) * R.D f = f - eM (-R.α) * R.sA f := by
  induction f using AddMonoidAlgebra.induction_on with
  | hM μ =>
    have : (of ℤ (Lat m)) (Multiplicative.ofAdd μ) = eM μ := by simp [eM]
    rw [this, D_eM, sA_eM]; exact R.Dm_dd μ
  | hadd x y hx hy => simp only [map_add, mul_add]; rw [hx, hy]; ring
  | hsmul r x hx =>
    simp only [map_smul, smul_eq_mul, mul_smul_comm, hx]
    simp [smul_sub, mul_smul_comm]

lemma sA_sA (f : Lau m) : R.sA (R.sA f) = f := by
  induction f using AddMonoidAlgebra.induction_on with
  | hM μ =>
    have : (of ℤ (Lat m)) (Multiplicative.ofAdd μ) = eM μ := by simp [eM]
    rw [this, sA_eM, sA_eM, R.sL_sL]
  | hadd x y hx hy => simp only [map_add]; rw [hx, hy]
  | hsmul r x hx => simp only [map_smul]; rw [hx]

lemma sA_eM_neg_α : R.sA (eM (-R.α)) = eM R.α := by
  rw [sA_eM, sL_apply, map_neg, R.h]; congr 1; module

instance : NoZeroDivisors (Lau m) := inferInstance

lemma one_sub_ne_zero (hα : R.α ≠ 0) : (1 - eM (-R.α) : Lau m) ≠ 0 := by
  intro h
  have := congrArg (fun x : Lau m => x.coeff 0) h
  have hne : (-R.α : Lat m) ≠ 0 := neg_ne_zero.mpr hα
  simp [eM, AddMonoidAlgebra.one_def, coeff_single, hne.symm] at this

/-- `D f` is invariant under the reflection. -/
theorem sA_D (hα : R.α ≠ 0) (f : Lau m) : R.sA (R.D f) = R.D f := by
  set u : Lau m := eM (-R.α) with hu
  set v : Lau m := eM R.α with hv
  have huv : u * v = 1 := by rw [hu, hv, mul_comm]; exact eM_mul_neg _
  have h1 := congrArg R.sA (R.D_dd f)
  rw [map_mul, map_sub, map_one, map_sub, map_mul, R.sA_sA, R.sA_eM_neg_α] at h1
  have h1' : (1 - v) * R.sA (R.D f) = R.sA f - v * f := h1
  apply mul_left_cancel₀ (R.one_sub_ne_zero hα)
  rw [R.D_dd f]
  linear_combination (-u) * h1' + (f - R.sA (R.D f)) * huv

/-- On reflection-invariant elements `D` is the identity. -/
theorem D_of_invariant (hα : R.α ≠ 0) (g : Lau m) (hg : R.sA g = g) : R.D g = g := by
  apply mul_left_cancel₀ (R.one_sub_ne_zero hα)
  rw [R.D_dd g, hg]; ring

/-- Idempotence `D² = D`. -/
theorem D_idem (hα : R.α ≠ 0) (f : Lau m) : R.D (R.D f) = R.D f :=
  R.D_of_invariant hα _ (R.sA_D hα f)

/-- Augmentation `ε : ℤ[Lat m] → ℤ`, `e^μ ↦ 1`. -/
noncomputable def aug : Lau m →ₐ[ℤ] ℤ :=
  AddMonoidAlgebra.lift ℤ ℤ (Lat m) 1

lemma aug_eM (μ : Lat m) : aug (eM μ) = 1 := by simp [aug, eM]

/-- `ε (D e^μ) = ⟨μ, α^∨⟩ + 1` in all three cases of the string formula. -/
theorem aug_Dm (μ : Lat m) : aug (R.Dm μ) = R.c μ + 1 := by
  by_cases h : 0 ≤ R.c μ
  · rw [Dm_nonneg R μ h, map_sum]; simp [aug_eM]; omega
  · rw [Dm, if_neg h, map_neg, map_sum]; simp [aug_eM]; omega

end RankOne

/-! ## Type C simple roots (standard labelling: node `i` ↔ `i.val`, long root last)

`α_i = ε_i - ε_{i+1}` for `i + 1 < m`, `α_{m-1} = 2 ε_{m-1}`;
`⟨μ, α_i^∨⟩ = μ_i - μ_{i+1}`, resp. `μ_{m-1}`.  The fundamental weight of the long node
is `ω = ε_1 + ⋯ + ε_m = (1,…,1)`. -/

/-- Simple root `α_i` of type `C_m`. -/
def alphaC (i : Fin m) : Lat m := fun j =>
  if j = i then (if i.val + 1 = m then 2 else 1) else if j.val = i.val + 1 then -1 else 0

/-- Coroot functional `⟨·, α_i^∨⟩`. -/
noncomputable def cC (i : Fin m) : Lat m →+ ℤ :=
  if h : i.val + 1 < m then
    Pi.evalAddMonoidHom (fun _ : Fin m => ℤ) i - Pi.evalAddMonoidHom (fun _ : Fin m => ℤ) ⟨i.val + 1, h⟩
  else Pi.evalAddMonoidHom (fun _ : Fin m => ℤ) i

lemma cC_apply_short (i : Fin m) (h : i.val + 1 < m) (μ : Lat m) :
    cC i μ = μ i - μ ⟨i.val + 1, h⟩ := by simp [cC, h]

lemma cC_apply_last (i : Fin m) (h : ¬ i.val + 1 < m) (μ : Lat m) : cC i μ = μ i := by
  simp [cC, h]

lemma cC_alphaC (i : Fin m) : cC i (alphaC i) = 2 := by
  by_cases h : i.val + 1 < m
  · rw [cC_apply_short i h]
    have hne : (⟨i.val + 1, h⟩ : Fin m) ≠ i := by simp [Fin.ext_iff]
    have hm : ¬ i.val + 1 = m := h.ne
    simp [alphaC, hne, hm]
  · rw [cC_apply_last i h]
    have : i.val + 1 = m := by omega
    simp [alphaC, this]

/-- The rank-one datum of the simple root `α_i` of type `C_m`. -/
noncomputable def simpleRO (i : Fin m) : RankOne m := ⟨alphaC i, cC i, cC_alphaC i⟩

lemma alphaC_ne_zero (i : Fin m) : alphaC i ≠ 0 := by
  intro h
  have := congrFun h i
  by_cases hl : i.val + 1 = m <;> simp [alphaC, hl] at this

/-- Demazure operator `D_i`. -/
noncomputable abbrev Dsimple (i : Fin m) : Lau m →ₗ[ℤ] Lau m := (simpleRO i).D

/-- Word operator: `Dword [i₁,…,i_k] = D_{i₁} ∘ ⋯ ∘ D_{i_k}` (`i_k` acts first). -/
noncomputable def Dword : List (Fin m) → Lau m →ₗ[ℤ] Lau m
  | [] => LinearMap.id
  | i :: L => (Dsimple i) ∘ₗ (Dword L)

lemma Dword_append (L₁ L₂ : List (Fin m)) (f : Lau m) :
    Dword (L₁ ++ L₂) f = Dword L₁ (Dword L₂ f) := by
  induction L₁ with
  | nil => rfl
  | cons i L ih => simp [Dword, ih]

/-- The fundamental weight `ω = ε_1 + ⋯ + ε_m` of the long node. -/
def omegaC : Lat m := fun _ => 1

lemma cC_omega_last (i : Fin m) (h : i.val + 1 = m) : cC i (-omegaC) = -1 := by
  have h' : ¬ i.val + 1 < m := by omega
  rw [cC_apply_last i h']; simp [omegaC]

lemma cC_omega_other (i : Fin m) (h : i.val + 1 < m) : cC i omegaC = 0 := by
  rw [cC_apply_short i h]; simp [omegaC]

/-- **Negative-one anchor.** `D_m e^{-ω_m} = 0`, from the `n = -1` case of the string formula. -/
theorem D_last_anchor (i : Fin m) (h : i.val + 1 = m) : Dsimple i (eM (-omegaC)) = 0 := by
  rw [Dsimple, RankOne.D_eM]
  exact (simpleRO i).Dm_neg_one _ (cC_omega_last i h)

/-- Algebraic vanishing: any word ending in the long node kills `e^{-ω}`. -/
theorem Dword_anchor_vanish (L : List (Fin m)) (i : Fin m) (h : i.val + 1 = m) :
    Dword (L ++ [i]) (eM (-omegaC)) = 0 := by
  rw [Dword_append]
  have : Dword [i] (eM (-omegaC)) = 0 := by
    simp [Dword, D_last_anchor i h]
  rw [this]; exact map_zero _

end DM3LG
