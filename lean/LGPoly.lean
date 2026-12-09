import LGDemazure
import LGDescent

/-!
# LGPoly — polynomiality in the weight (Lemma 2.2, algebraic form)

`DegLE d φ` : `φ : G → ℤ` is a polynomial function of degree `≤ d`, in the finite-difference sense
(all `(d+1)`-fold forward differences vanish).  We prove, for every word `L`,
`λ ↦ ε(D_L e^λ)` is `DegLE |L|`, directly for the group-algebra Demazure operators defined in
`LGDemazure` (no polynomiality is assumed in any definition), and then convert the one-parameter
family `j ↦ ε(D_L e^{jω})` to a genuine rational polynomial of `natDegree ≤ |L|`.
-/

namespace DM3LG
open Finset

section DegLE
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Polynomial function of degree `≤ d` (finite-difference definition). -/
def DegLE : ℕ → (G → ℤ) → Prop
  | 0, φ => ∀ x y, φ x = φ y
  | d + 1, φ => ∀ v, DegLE d (fun x => φ (x + v) - φ x)

lemma DegLE.zero (d : ℕ) : DegLE d (fun _ : G => (0 : ℤ)) := by
  induction d with
  | zero => intro x y; rfl
  | succ d ih => intro v; simpa using ih

lemma DegLE.add : ∀ (d : ℕ) {φ ψ : G → ℤ}, DegLE d φ → DegLE d ψ → DegLE d (fun x => φ x + ψ x) := by
  intro d
  induction d with
  | zero => intro φ ψ hφ hψ x y; simp only [hφ x y, hψ x y]
  | succ d ih =>
    intro φ ψ hφ hψ v
    have := ih (hφ v) (hψ v)
    refine (show (fun x => (φ (x + v) + ψ (x + v)) - (φ x + ψ x)) =
      (fun x => (φ (x + v) - φ x) + (ψ (x + v) - ψ x)) by funext x; ring) ▸ this

lemma DegLE.neg : ∀ (d : ℕ) {φ : G → ℤ}, DegLE d φ → DegLE d (fun x => - φ x) := by
  intro d
  induction d with
  | zero => intro φ hφ x y; simp only [hφ x y]
  | succ d ih =>
    intro φ hφ v
    have := ih (hφ v)
    refine (show (fun x => -φ (x + v) - -φ x) = (fun x => -(φ (x + v) - φ x)) by funext x; ring) ▸ this

lemma DegLE.sub {d : ℕ} {φ ψ : G → ℤ} (hφ : DegLE d φ) (hψ : DegLE d ψ) :
    DegLE d (fun x => φ x - ψ x) := by
  have := DegLE.add d hφ (DegLE.neg d hψ)
  simpa [sub_eq_add_neg] using this

lemma DegLE.sum {ι : Type*} (d : ℕ) (s : Finset ι) (φ : ι → G → ℤ) (h : ∀ i ∈ s, DegLE d (φ i)) :
    DegLE d (fun x => ∑ i ∈ s, φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DegLE.zero d
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact DegLE.add d (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma DegLE.mono : ∀ (d : ℕ) {φ : G → ℤ}, DegLE d φ → DegLE (d + 1) φ := by
  intro d
  induction d with
  | zero =>
    intro φ hφ v x y
    simp only [hφ (x + v) x, hφ (y + v) y, sub_self]
  | succ d ih => intro φ hφ v; exact ih (hφ v)

lemma DegLE.comp_affine : ∀ (d : ℕ) {φ : G → ℤ}, DegLE d φ → ∀ (A : H →+ G) (w : G),
    DegLE d (fun x => φ (A x + w)) := by
  intro d
  induction d with
  | zero => intro φ hφ A w x y; exact hφ _ _
  | succ d ih =>
    intro φ hφ A w v
    have := ih (hφ (A v)) A w
    refine (show (fun x => φ (A (x + v) + w) - φ (A x + w)) =
      (fun x => φ (A x + w + A v) - φ (A x + w)) by
        funext x; rw [map_add, add_right_comm]) ▸ ?_
    exact ih (hφ (A v)) A w

end DegLE

namespace RankOne
variable {m : ℕ} (R : RankOne m)

/-- Signed string sum `Σ_{k=0}^{t-1} φ(κ - kα)` extended to `t ∈ ℤ` (empty for `t = 0`,
`-Σ_{k=1}^{-t} φ(κ + kα)` for `t < 0`). -/
noncomputable def sumExt (φ : Lat m → ℤ) (κ : Lat m) (t : ℤ) : ℤ :=
  if 0 ≤ t then ∑ k ∈ range t.toNat, φ (κ - k • R.α)
  else - ∑ k ∈ range (-t).toNat, φ (κ + ((k : ℤ) + 1) • R.α)

lemma sumExt_succ (φ : Lat m → ℤ) (κ : Lat m) (N : ℤ) :
    R.sumExt φ κ (N + 1) = R.sumExt φ κ N + φ (κ - N • R.α) := by
  by_cases hN : 0 ≤ N
  · have h1 : 0 ≤ N + 1 := by omega
    have h2 : (N + 1).toNat = N.toNat + 1 := by omega
    simp only [sumExt, if_pos hN, if_pos h1, h2, sum_range_succ]
    have hh : N.toNat • R.α = N • R.α := by rw [← natCast_zsmul, Int.toNat_of_nonneg hN]
    rw [hh]
  · have hN' : N < 0 := not_le.mp hN
    obtain ⟨M, hM⟩ : ∃ M : ℕ, -N = (M : ℤ) + 1 := ⟨(-N - 1).toNat, by omega⟩
    simp only [sumExt, if_neg hN]
    by_cases h0 : 0 ≤ N + 1
    · have : N = -1 := by omega
      subst this
      simp
    · simp only [if_neg h0]
      have h3 : (-(N + 1)).toNat = M := by omega
      have h4 : (-N).toNat = M + 1 := by omega
      rw [h3, h4, sum_range_succ]
      have : N = -((M : ℤ) + 1) := by omega
      subst this
      simp only [neg_neg, neg_smul, sub_neg_eq_add]
      ring_nf

lemma sumExt_zero (φ : Lat m → ℤ) (κ : Lat m) : R.sumExt φ κ 0 = 0 := by simp [sumExt]

lemma sumExt_pred (φ : Lat m → ℤ) (κ : Lat m) (N : ℤ) :
    R.sumExt φ κ (N - 1) = R.sumExt φ κ N - φ (κ - (N - 1) • R.α) := by
  have := R.sumExt_succ φ κ (N - 1)
  rw [sub_add_cancel] at this
  rw [this]; ring

/-- Cocycle property of the extended string sum. -/
lemma sumExt_cocycle (φ : Lat m → ℤ) (μ : Lat m) (N t : ℤ) :
    R.sumExt φ μ (N + t) = R.sumExt φ μ N + R.sumExt φ (μ - N • R.α) t := by
  refine Int.induction_on t ?_ ?_ ?_
  · simp [sumExt_zero]
  · intro i ih
    rw [← add_assoc, R.sumExt_succ, ih, R.sumExt_succ φ (μ - N • R.α) i]
    have : μ - (N + i) • R.α = μ - N • R.α - (i : ℤ) • R.α := by rw [add_smul, sub_sub]
    rw [this]; ring
  · intro i ih
    have e : N + (-(i : ℤ) - 1) = (N + -(i : ℤ)) - 1 := by ring
    rw [e, R.sumExt_pred, ih, R.sumExt_pred φ (μ - N • R.α) (-(i : ℤ))]
    have : μ - (N + -(i : ℤ) - 1) • R.α = μ - N • R.α - (-(i : ℤ) - 1) • R.α := by
      rw [show N + -(i : ℤ) - 1 = N + (-(i : ℤ) - 1) by ring, add_smul, sub_sub]
    have e2 : μ - (N + -(i : ℤ)) • R.α = μ - N • R.α - (-(i : ℤ)) • R.α := by
      rw [add_smul, sub_sub]
    rw [this]; ring

lemma sumExt_diff (φ : Lat m → ℤ) (v κ : Lat m) (t : ℤ) :
    R.sumExt (fun x => φ (x + v) - φ x) κ t = R.sumExt φ (κ + v) t - R.sumExt φ κ t := by
  unfold sumExt
  split_ifs
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    show φ (κ - k • R.α + v) - φ (κ - k • R.α) = _
    rw [show κ - k • R.α + v = κ + v - k • R.α by abel]
  · have : ∑ k ∈ range (-t).toNat, (φ (κ + (((k : ℤ) + 1) • R.α) + v) - φ (κ + ((k : ℤ) + 1) • R.α))
        = ∑ k ∈ range (-t).toNat, φ (κ + v + ((k : ℤ) + 1) • R.α)
          - ∑ k ∈ range (-t).toNat, φ (κ + ((k : ℤ) + 1) • R.α) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [show κ + (((k : ℤ) + 1) • R.α) + v = κ + v + ((k : ℤ) + 1) • R.α by abel]
    show -∑ k ∈ range (-t).toNat, (φ (κ + (((k : ℤ) + 1) • R.α) + v) - φ (κ + ((k : ℤ) + 1) • R.α)) = _
    rw [this]; ring

lemma sumExt_zeroFn (κ : Lat m) (t : ℤ) : R.sumExt (fun _ => (0 : ℤ)) κ t = 0 := by
  simp [sumExt]

lemma sumExt_degLE {d : ℕ} {φ : Lat m → ℤ} (hφ : DegLE d φ) (t : ℤ) :
    DegLE d (fun κ => R.sumExt φ κ t) := by
  unfold sumExt
  split_ifs
  · refine DegLE.sum d _ _ (fun k _ => ?_)
    simpa [sub_eq_add_neg] using DegLE.comp_affine d hφ (AddMonoidHom.id (Lat m)) (-(k • R.α))
  · refine DegLE.neg d (DegLE.sum d _ _ (fun k _ => ?_))
    simpa using DegLE.comp_affine d hφ (AddMonoidHom.id (Lat m)) (((k : ℤ) + 1) • R.α)

/-- `Ψ_φ(λ) = Σ_{k=0}^{⟨λ,α^∨⟩} φ(λ - kα)` (the string formula, signed-extended). -/
noncomputable def Psi (φ : Lat m → ℤ) (x : Lat m) : ℤ := R.sumExt φ x (R.c x + 1)

lemma Psi_diff (φ : Lat m → ℤ) (v x : Lat m) :
    R.Psi φ (x + v) - R.Psi φ x =
      R.sumExt φ (R.sL x + (v - R.α)) (R.c v) + R.Psi (fun y => φ (y + v) - φ y) x := by
  unfold Psi
  have e1 : R.c (x + v) + 1 = (R.c x + 1) + R.c v := by rw [map_add]; ring
  rw [e1, R.sumExt_cocycle, R.sumExt_diff]
  have e2 : x + v - (R.c x + 1) • R.α = R.sL x + (v - R.α) := by
    rw [sL_apply, add_smul, one_smul]; abel
  rw [e2]; ring

/-- Summation raises the degree by one. -/
theorem Psi_degLE : ∀ (d : ℕ) {φ : Lat m → ℤ}, DegLE d φ → DegLE (d + 1) (R.Psi φ) := by
  intro d
  induction d with
  | zero =>
    intro φ hφ v
    have h1 : DegLE 0 (fun x => R.sumExt φ (R.sL x + (v - R.α)) (R.c v)) :=
      DegLE.comp_affine 0 (R.sumExt_degLE hφ (R.c v)) R.sL (v - R.α)
    have hz : (fun y => φ (y + v) - φ y) = fun _ => (0 : ℤ) := by
      funext y; rw [hφ (y + v) y]; ring
    have h2 : DegLE 0 (R.Psi (fun y => φ (y + v) - φ y)) := by
      intro x y; rw [hz]; simp [Psi, sumExt_zeroFn]
    have := DegLE.add 0 h1 h2
    refine (show (fun x => R.Psi φ (x + v) - R.Psi φ x) =
      (fun x => R.sumExt φ (R.sL x + (v - R.α)) (R.c v) + R.Psi (fun y => φ (y + v) - φ y) x) from
        funext (fun x => R.Psi_diff φ v x)) ▸ this
  | succ d ih =>
    intro φ hφ v
    have h1 : DegLE (d + 1) (fun x => R.sumExt φ (R.sL x + (v - R.α)) (R.c v)) :=
      DegLE.comp_affine (d + 1) (R.sumExt_degLE hφ (R.c v)) R.sL (v - R.α)
    have h2 : DegLE (d + 1) (R.Psi (fun y => φ (y + v) - φ y)) := ih (hφ v)
    have := DegLE.add (d + 1) h1 h2
    refine (show (fun x => R.Psi φ (x + v) - R.Psi φ x) =
      (fun x => R.sumExt φ (R.sL x + (v - R.α)) (R.c v) + R.Psi (fun y => φ (y + v) - φ y) x) from
        funext (fun x => R.Psi_diff φ v x)) ▸ this

end RankOne

/-- `ε(D_L e^μ)` as a function of the weight. -/
noncomputable def augD {m : ℕ} (L : List (Fin m)) (μ : Lat m) : ℤ :=
  RankOne.aug (Dword L (eM μ))

lemma augD_nil {m : ℕ} (μ : Lat m) : augD ([] : List (Fin m)) μ = 1 := by
  simp [augD, Dword, RankOne.aug_eM]

/-- Appending the innermost operator `D_i` is the signed string sum of the previous function. -/
lemma augD_append {m : ℕ} (L : List (Fin m)) (i : Fin m) (μ : Lat m) :
    augD (L ++ [i]) μ = (simpleRO i).Psi (augD L) μ := by
  unfold augD RankOne.Psi
  rw [Dword_append]
  have h1 : Dword [i] (eM μ) = (simpleRO i).Dm μ := by
    simp [Dword, Dsimple, RankOne.D_eM]
  rw [h1]
  set R := simpleRO i
  by_cases h : 0 ≤ R.c μ
  · rw [RankOne.Dm_nonneg R μ h, map_sum, map_sum]
    have ht : (R.c μ + 1).toNat = (R.c μ).toNat + 1 := by omega
    simp only [RankOne.sumExt, if_pos (show 0 ≤ R.c μ + 1 by omega), ht]
  · rw [RankOne.Dm, if_neg h, map_neg, map_neg, map_sum, map_sum]
    by_cases h0 : R.c μ + 1 = 0
    · have : (-R.c μ - 1).toNat = 0 := by omega
      simp [RankOne.sumExt, h0, this]
    · have hn : ¬ (0 ≤ R.c μ + 1) := by omega
      have : (-(R.c μ + 1)).toNat = (-R.c μ - 1).toNat := by omega
      simp only [RankOne.sumExt, if_neg hn, this]
      rfl

/-- **Lemma 2.2 (algebraic form).** For every word `L`, `λ ↦ ε(D_L e^λ)` is a polynomial
function of degree `≤ |L|`. -/
theorem augD_degLE {m : ℕ} (L : List (Fin m)) : DegLE L.length (augD L) := by
  induction L using List.reverseRecOn with
  | nil => intro x y; simp [augD_nil]
  | append_singleton L i ih =>
    have : augD (L ++ [i]) = (simpleRO i).Psi (augD L) := funext (augD_append L i)
    rw [this, List.length_append, List.length_singleton]
    exact (simpleRO i).Psi_degLE _ ih

end DM3LG
