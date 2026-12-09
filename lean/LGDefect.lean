import Mathlib
import LGSigned
import LGWeightId

/-!
# LGDefect — the Schubert character defect as a signed-contribution family

For a cover step `S0' → S0` at node `i` the defect is
`E = wgfMaps j S0 − D_i (wgfMaps j S0')` (as an element of `ℤ[Lat m]`), **defined without assuming it
vanishes**.  We exhibit it as the residual of an explicit finite signed-contribution family
(`+1` for every admissible map `G` of `S0`; `−sgn` for each position `k` of the Demazure string of each
admissible map `G'` of `S0'`), compute its flux, and prove the generic cancellation consequences
(`E = 0 ⟺ paired ⟺` existence of a sign-reversing weight-preserving involution).
The vanishing of `E` is NOT proved here (`WeightedIdConcrete` remains open).
-/
namespace DM3LG
open RankOne AddMonoidAlgebra

variable {m : ℕ}

noncomputable instance fintypeMono' (j : ℕ) (S0 : Finset (Fin m)) :
    Fintype (MonoParityMap j (Dg S0)) := Fintype.ofFinite _

section string
variable (R : RankOne m)

/-- number of terms of the (signed) Demazure string of `e^μ` -/
def strLen (μ : Lat m) : ℕ := if 0 ≤ R.c μ then (R.c μ).toNat + 1 else (-R.c μ - 1).toNat
/-- sign of the string -/
def strSgn (μ : Lat m) : ℤ := if 0 ≤ R.c μ then 1 else -1
/-- position `k` of the string -/
def strWt (μ : Lat m) (k : ℕ) : Lat m := if 0 ≤ R.c μ then μ - k • R.α else μ + (k + 1) • R.α

theorem strSgn_cases (μ : Lat m) : strSgn R μ = 1 ∨ strSgn R μ = -1 := by
  unfold strSgn; split_ifs <;> simp

/-- `D e^μ` is the signed sum over its string -/
theorem Dm_eq_sum (μ : Lat m) :
    R.Dm μ = ∑ k ∈ Finset.range (strLen R μ), strSgn R μ • eM (strWt R μ k) := by
  unfold Dm strLen strSgn strWt
  split_ifs with h
  · simp
  · simp [Finset.sum_neg_distrib]

end string

variable (S0 S0' : Finset (Fin m)) (i : Fin m) (j : ℕ)

/-- index type of the defect contributions -/
abbrev DefectIdx : Type :=
  MonoParityMap j (Dg S0) ⊕ (Σ G' : MonoParityMap j (Dg S0'), Fin (strLen (simpleRO i) (wtVec G')))

noncomputable instance : Fintype (DefectIdx S0 S0' i j) :=
  inferInstanceAs (Fintype (MonoParityMap j (Dg S0) ⊕ (Σ G' : MonoParityMap j (Dg S0'), Fin (strLen (simpleRO i) (wtVec G')))))

/-- the defect as signed contributions -/
noncomputable def defectContribs : SignedContribs (Lat m) (DefectIdx S0 S0' i j) where
  σ := fun x => match x with
    | .inl _ => 1
    | .inr p => - strSgn (simpleRO i) (wtVec p.1)
  hσ := by
    intro x; rcases x with _ | p
    · simp
    · rcases strSgn_cases (simpleRO i) (wtVec p.1) with h | h <;> simp [h]
  w := fun x => match x with
    | .inl G => wtVec G
    | .inr p => strWt (simpleRO i) (wtVec p.1) p.2.val

/-- the Schubert character defect (not assumed to vanish) -/
noncomputable def charDefect : Lau m := wgfMaps j S0 - Dsimple i (wgfMaps j S0')

theorem wgfMaps_eq_sum :
    wgfMaps j S0 = ∑ G : MonoParityMap j (Dg S0), eM (wtVec G) := by
  unfold wgfMaps wgf
  convert rfl

theorem defect_eq_residual : charDefect S0 S0' i j = (defectContribs S0 S0' i j).residual := by
  unfold charDefect SignedContribs.residual
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, wgfMaps_eq_sum, wgfMaps_eq_sum, map_sum]
  have h1 : ∀ G' : MonoParityMap j (Dg S0'), Dsimple i (eM (wtVec G'))
      = ∑ k : Fin (strLen (simpleRO i) (wtVec G')),
          strSgn (simpleRO i) (wtVec G') • eM (strWt (simpleRO i) (wtVec G') k.val) := by
    intro G'
    rw [show Dsimple i = (simpleRO i).D from rfl, RankOne.D_eM, Dm_eq_sum,
      Fin.sum_univ_eq_sum_range
        (fun k => strSgn (simpleRO i) (wtVec G') • eM (strWt (simpleRO i) (wtVec G') k))]
  rw [Finset.sum_congr rfl (fun G' _ => h1 G'), sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun G _ => rfl) ?_
  refine Finset.sum_congr rfl fun G' _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [eM, smul_single, single_neg, defectContribs]

/-- flux of the defect: number of admissible maps of `S0` plus total Demazure string length -/
theorem defect_flux : (defectContribs S0 S0' i j).flux =
    Fintype.card (MonoParityMap j (Dg S0)) +
      ∑ G' : MonoParityMap j (Dg S0'), strLen (simpleRO i) (wtVec G') := by
  rw [SignedContribs.flux_eq_card, Fintype.card_sum, Fintype.card_sigma]
  simp

/-- the Schubert character identity for this cover is equivalent to exact cancellation
(weight-preserving pairing of the signed contributions): not assumed, only reformulated. -/
theorem charDefect_eq_zero_iff_paired :
    charDefect S0 S0' i j = 0 ↔ (defectContribs S0 S0' i j).Paired := by
  rw [defect_eq_residual, SignedContribs.residual_eq_zero_iff_paired]

/-- conditional constructive form: an explicit involution proves `D_i W(S0') = W(S0)`. -/
theorem demazure_step_of_involution (h : (defectContribs S0 S0' i j).HasInvolution) :
    Dsimple i (wgfMaps j S0') = wgfMaps j S0 := by
  have h0 : charDefect S0 S0' i j = 0 := by
    rw [defect_eq_residual]; exact SignedContribs.residual_eq_zero_of_involution _ h
  unfold charDefect at h0
  exact (sub_eq_zero.mp h0).symm

end DM3LG

open DM3LG in
#print axioms defect_eq_residual
open DM3LG in
#print axioms defect_flux
open DM3LG in
#print axioms charDefect_eq_zero_iff_paired
open DM3LG in
#print axioms demazure_step_of_involution
