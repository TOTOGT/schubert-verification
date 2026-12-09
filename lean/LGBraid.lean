import LGDemazure
import LGBraidField

/-!
# LGBraid — commutation and braid relations for the Demazure operators

Transfer of the field-level identities of `LGBraidField` to the group algebra
`ℤ[Lat m]` through its fraction field.  Nothing here is assumed: all relations are derived from
the string formula of `LGDemazure`.
-/
namespace DM3LG
open Finset AddMonoidAlgebra

variable {m : ℕ}

/-- Fraction field of the group algebra. -/
abbrev KK (m : ℕ) := FractionRing (Lau m)

instance : IsDomain (Lau m) := inferInstance

lemma one_sub_eM_ne {β : Lat m} (hβ : β ≠ 0) : (1 - eM (-β) : Lau m) ≠ 0 := by
  intro h
  have := congrArg (fun x : Lau m => x.coeff 0) h
  have hne : (-β : Lat m) ≠ 0 := neg_ne_zero.mpr hβ
  simp [eM, AddMonoidAlgebra.one_def, coeff_single, hne.symm] at this

namespace RankOne
variable (R : RankOne m)

/-- The reflection as a ring endomorphism of `ℤ[Lat m]`. -/
noncomputable def sRing : Lau m →+* Lau m := R.sA.toRingHom

lemma sRing_apply (f : Lau m) : R.sRing f = R.sA f := rfl

lemma sRing_inj : Function.Injective R.sRing := fun a b h => by
  have := congrArg R.sA (show R.sA a = R.sA b from h)
  rwa [R.sA_sA, R.sA_sA] at this

/-- The reflection on the fraction field. -/
noncomputable def sK : KK m →+* KK m :=
  IsFractionRing.lift (A := Lau m) (g := (algebraMap (Lau m) (KK m)).comp R.sRing)
    ((IsFractionRing.injective (Lau m) (KK m)).comp R.sRing_inj)

lemma sK_alg (f : Lau m) : R.sK (algebraMap (Lau m) (KK m) f) = algebraMap (Lau m) (KK m) (R.sA f) := by
  unfold sK; rw [IsFractionRing.lift_algebraMap]; rfl

lemma sK_sK (y : KK m) : R.sK (R.sK y) = y := by
  have : R.sK.comp R.sK = RingHom.id _ :=
    IsFractionRing.ringHom_ext (A := Lau m) (fun x => by simp [sK_alg, sA_sA])
  exact RingHom.congr_fun this y

/-- `u = e^{-α}` in the fraction field. -/
noncomputable def uK : KK m := algebraMap (Lau m) (KK m) (eM (-R.α))

lemma sK_uK : R.sK R.uK = R.uK⁻¹ := by
  unfold uK
  rw [sK_alg, sA_eM_neg_α]
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, mul_comm, eM_mul_neg]; simp

lemma uK_ne_zero : R.uK ≠ 0 := by
  intro h
  have h1 : algebraMap (Lau m) (KK m) (eM (-R.α)) * algebraMap (Lau m) (KK m) (eM R.α) = 1 := by
    rw [← map_mul, mul_comm, eM_mul_neg, map_one]
  unfold uK at h
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- Divided difference on the fraction field agrees with `D` on the group algebra. -/
lemma D_alg (hα : R.α ≠ 0) (f : Lau m) :
    algebraMap (Lau m) (KK m) (R.D f) = ddf R.uK R.sK (algebraMap (Lau m) (KK m) f) := by
  have hne : (1 : KK m) - R.uK ≠ 0 := by
    have := (IsFractionRing.injective (Lau m) (KK m)).ne (R.one_sub_ne_zero hα)
    simpa [uK] using this
  unfold ddf
  rw [eq_div_iff hne]
  have h := congrArg (algebraMap (Lau m) (KK m)) (R.D_dd f)
  simp only [map_mul, map_sub, map_one] at h
  rw [sK_alg]
  unfold uK at *
  rw [mul_comm]; exact h

lemma sK_uK_other (R2 : RankOne m) (a : ℕ) (h : R.c R2.α = -(a : ℤ)) :
    R.sK R2.uK = R2.uK * R.uK ^ a := by
  unfold uK
  rw [sK_alg, sA_eM, ← map_pow, ← map_mul, ← eM_nsmul, ← eM_add]
  congr 2
  rw [sL_apply, map_neg, h]
  simp [neg_smul]; abel

section lattice
variable (R1 R2 : RankOne m)

lemma comm_lat (h12 : R1.c R2.α = 0) (h21 : R2.c R1.α = 0) (μ : Lat m) :
    R1.sL (R2.sL μ) = R2.sL (R1.sL μ) := by
  simp only [sL_apply, map_sub, map_zsmul, h12, h21, R1.h, R2.h, smul_eq_mul]
  module

lemma braid3_lat (h12 : R1.c R2.α = -1) (h21 : R2.c R1.α = -1) (μ : Lat m) :
    R1.sL (R2.sL (R1.sL μ)) = R2.sL (R1.sL (R2.sL μ)) := by
  simp only [sL_apply, map_sub, map_zsmul, h12, h21, R1.h, R2.h, smul_eq_mul]
  module

lemma braid4_lat (h12 : R1.c R2.α = -2) (h21 : R2.c R1.α = -1) (μ : Lat m) :
    R1.sL (R2.sL (R1.sL (R2.sL μ))) = R2.sL (R1.sL (R2.sL (R1.sL μ))) := by
  simp only [sL_apply, map_sub, map_zsmul, h12, h21, R1.h, R2.h, smul_eq_mul]
  module

end lattice

section words
variable (R1 R2 : RankOne m)

private lemma of_eq_eM (μ : Lat m) : (of ℤ (Lat m)) (Multiplicative.ofAdd μ) = eM μ := by simp [eM]

lemma sA_comm (h12 : R1.c R2.α = 0) (h21 : R2.c R1.α = 0) (f : Lau m) :
    R1.sA (R2.sA f) = R2.sA (R1.sA f) := by
  induction f using AddMonoidAlgebra.induction_on with
  | hM μ => rw [of_eq_eM]; simp only [R1.sA_eM, R2.sA_eM, comm_lat R1 R2 h12 h21]
  | hadd x y hx hy => simp only [map_add]; rw [hx, hy]
  | hsmul r x hx => simp only [map_smul]; rw [hx]

lemma sA_braid3 (h12 : R1.c R2.α = -1) (h21 : R2.c R1.α = -1) (f : Lau m) :
    R1.sA (R2.sA (R1.sA f)) = R2.sA (R1.sA (R2.sA f)) := by
  induction f using AddMonoidAlgebra.induction_on with
  | hM μ => rw [of_eq_eM]; simp only [R1.sA_eM, R2.sA_eM, braid3_lat R1 R2 h12 h21]
  | hadd x y hx hy => simp only [map_add]; rw [hx, hy]
  | hsmul r x hx => simp only [map_smul]; rw [hx]

lemma sA_braid4 (h12 : R1.c R2.α = -2) (h21 : R2.c R1.α = -1) (f : Lau m) :
    R1.sA (R2.sA (R1.sA (R2.sA f))) = R2.sA (R1.sA (R2.sA (R1.sA f))) := by
  induction f using AddMonoidAlgebra.induction_on with
  | hM μ => rw [of_eq_eM]; simp only [R1.sA_eM, R2.sA_eM, braid4_lat R1 R2 h12 h21]
  | hadd x y hx hy => simp only [map_add]; rw [hx, hy]
  | hsmul r x hx => simp only [map_smul]; rw [hx]

lemma sK_comm (h12 : R1.c R2.α = 0) (h21 : R2.c R1.α = 0) (y : KK m) :
    R1.sK (R2.sK y) = R2.sK (R1.sK y) := by
  have : R1.sK.comp R2.sK = R2.sK.comp R1.sK :=
    IsFractionRing.ringHom_ext (A := Lau m) (fun x => by simp [sK_alg, sA_comm R1 R2 h12 h21])
  exact RingHom.congr_fun this y

lemma sK_braid3 (h12 : R1.c R2.α = -1) (h21 : R2.c R1.α = -1) (y : KK m) :
    R1.sK (R2.sK (R1.sK y)) = R2.sK (R1.sK (R2.sK y)) := by
  have : R1.sK.comp (R2.sK.comp R1.sK) = R2.sK.comp (R1.sK.comp R2.sK) :=
    IsFractionRing.ringHom_ext (A := Lau m) (fun x => by simp [sK_alg, sA_braid3 R1 R2 h12 h21])
  exact RingHom.congr_fun this y

lemma sK_braid4 (h12 : R1.c R2.α = -2) (h21 : R2.c R1.α = -1) (y : KK m) :
    R1.sK (R2.sK (R1.sK (R2.sK y))) = R2.sK (R1.sK (R2.sK (R1.sK y))) := by
  have : R1.sK.comp (R2.sK.comp (R1.sK.comp R2.sK)) = R2.sK.comp (R1.sK.comp (R2.sK.comp R1.sK)) :=
    IsFractionRing.ringHom_ext (A := Lau m) (fun x => by simp [sK_alg, sA_braid4 R1 R2 h12 h21])
  exact RingHom.congr_fun this y

lemma hm_of (hind : ∀ x y : ℕ, x • R1.α + y • R2.α = 0 → x = 0 ∧ y = 0) (a b : ℕ)
    (hab : a ≠ 0 ∨ b ≠ 0) : (1 : KK m) - R1.uK ^ a * R2.uK ^ b ≠ 0 := by
  have e : R1.uK ^ a * R2.uK ^ b = algebraMap (Lau m) (KK m) (eM (-(a • R1.α + b • R2.α))) := by
    have : -(a • R1.α + b • R2.α) = a • (-R1.α) + b • (-R2.α) := by rw [smul_neg, smul_neg, ← neg_add]
    rw [this, eM_add, eM_nsmul, eM_nsmul, map_mul, map_pow, map_pow]; rfl
  have hβ : a • R1.α + b • R2.α ≠ 0 := by
    intro h; have := hind a b h; omega
  intro h
  rw [e, ← map_one (algebraMap (Lau m) (KK m)), ← map_sub] at h
  exact one_sub_eM_ne hβ ((IsFractionRing.injective (Lau m) (KK m)) (by simpa using h))

end words

section theorems
variable (R1 R2 : RankOne m)

theorem D_comm (hα1 : R1.α ≠ 0) (hα2 : R2.α ≠ 0)
    (hind : ∀ x y : ℕ, x • R1.α + y • R2.α = 0 → x = 0 ∧ y = 0)
    (h12 : R1.c R2.α = 0) (h21 : R2.c R1.α = 0) (f : Lau m) :
    R1.D (R2.D f) = R2.D (R1.D f) := by
  apply IsFractionRing.injective (Lau m) (KK m)
  simp only [D_alg R1 hα1, D_alg R2 hα2]
  have hp : R1.uK ≠ 0 := R1.uK_ne_zero
  have hq : R2.uK ≠ 0 := R2.uK_ne_zero
  have n1 : (1 : KK m) - R1.uK ≠ 0 := by simpa using hm_of R1 R2 hind 1 0 (by simp)
  have n2 : (1 : KK m) - R2.uK ≠ 0 := by simpa using hm_of R1 R2 hind 0 1 (by simp)
  exact comm_field R1.sK R2.sK R1.uK R2.uK R1.sK_sK R2.sK_sK (sK_comm R1 R2 h12 h21)
    R1.sK_uK (by simpa using R1.sK_uK_other R2 0 (by simpa using h12))
    (by simpa using R2.sK_uK_other R1 0 (by simpa using h21)) R2.sK_uK hp hq n1 n2 _

theorem D_braid3 (hα1 : R1.α ≠ 0) (hα2 : R2.α ≠ 0)
    (hind : ∀ x y : ℕ, x • R1.α + y • R2.α = 0 → x = 0 ∧ y = 0)
    (h12 : R1.c R2.α = -1) (h21 : R2.c R1.α = -1) (f : Lau m) :
    R1.D (R2.D (R1.D f)) = R2.D (R1.D (R2.D f)) := by
  apply IsFractionRing.injective (Lau m) (KK m)
  simp only [D_alg R1 hα1, D_alg R2 hα2]
  have hp : R1.uK ≠ 0 := R1.uK_ne_zero
  have hq : R2.uK ≠ 0 := R2.uK_ne_zero
  have n1 : (1 : KK m) - R1.uK ≠ 0 := by simpa using hm_of R1 R2 hind 1 0 (by simp)
  have n2 : (1 : KK m) - R2.uK ≠ 0 := by simpa using hm_of R1 R2 hind 0 1 (by simp)
  have n3 : (1 : KK m) - R1.uK * R2.uK ≠ 0 := by simpa using hm_of R1 R2 hind 1 1 (by simp)
  exact braid3_field R1.sK R2.sK R1.uK R2.uK R1.sK_sK R2.sK_sK (sK_braid3 R1 R2 h12 h21)
    R1.sK_uK (by simpa using R1.sK_uK_other R2 1 (by simpa using h12))
    (by simpa using R2.sK_uK_other R1 1 (by simpa using h21)) R2.sK_uK hp hq n1 n2 n3 _

theorem D_braid4 (hα1 : R1.α ≠ 0) (hα2 : R2.α ≠ 0)
    (hind : ∀ x y : ℕ, x • R1.α + y • R2.α = 0 → x = 0 ∧ y = 0)
    (h12 : R1.c R2.α = -2) (h21 : R2.c R1.α = -1) (f : Lau m) :
    R1.D (R2.D (R1.D (R2.D f))) = R2.D (R1.D (R2.D (R1.D f))) := by
  apply IsFractionRing.injective (Lau m) (KK m)
  simp only [D_alg R1 hα1, D_alg R2 hα2]
  have hp : R1.uK ≠ 0 := R1.uK_ne_zero
  have hq : R2.uK ≠ 0 := R2.uK_ne_zero
  exact braid4_field R1.sK R2.sK R1.uK R2.uK R1.sK_sK R2.sK_sK (sK_braid4 R1 R2 h12 h21)
    R1.sK_uK (by simpa using R1.sK_uK_other R2 2 (by simpa using h12))
    (by simpa using R2.sK_uK_other R1 1 (by simpa using h21)) R2.sK_uK hp hq
    (hm_of R1 R2 hind) _

end theorems

end RankOne
end DM3LG
