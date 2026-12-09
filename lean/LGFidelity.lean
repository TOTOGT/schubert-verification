import Mathlib
import LGCharacter

/-!
# LGFidelity — the manuscript's orbit labelling (`LGTypeC`: coordinate `t = m − i`, `ofSet S`,
`PRoot`, `pair`, `refl`, `ell`) versus the Demazure-side standard labelling (`LGDemazure`, long node
last) and the sign-vector convention `signOfSet`.  Everything is proved; nothing is a convention.

* `castWt` : transport `Lat m → Wt m` by `rev`.
* `castWt_signOfSet`   : `castWt (signOfSet S) = ofSet S`.
* `nu_signOfSet`       : `ν(signOfSet S) = Σ_{t∈S}(t+1) = ell (ofSet S)`.
* `pair_msRoot`        : manuscript pairing with the manuscript simple root = our `cC`.
* `rootVec_msRoot`     : the manuscript simple root vector = `castWt (alphaC i)`.
* `castWt_sL`          : `castWt (s_i μ) = refl (msRoot i) (castWt μ)`.
-/
namespace DM3LG
open RankOne

variable {m : ℕ}

/-- transport of Demazure-side weights to the manuscript's reversed labelling -/
def castWt (μ : Lat m) : Wt m := fun t => ((μ (Fin.rev t) : ℤ) : ℚ)

lemma castWt_add (a b : Lat m) : castWt (a + b) = castWt a + castWt b := by
  funext t; simp [castWt]
lemma castWt_sub (a b : Lat m) : castWt (a - b) = castWt a - castWt b := by
  funext t; simp [castWt]
lemma castWt_zsmul (n : ℤ) (a : Lat m) : castWt (n • a) = (n : ℚ) • castWt a := by
  funext t; simp [castWt]

theorem castWt_signOfSet (S : Finset (Fin m)) : castWt (signOfSet S) = ofSet S := by
  funext t
  simp only [castWt, signOfSet, ofSet, Fin.rev_rev]
  split_ifs <;> simp

theorem nu_signOfSet (S : Finset (Fin m)) :
    nu (signOfSet S) = ∑ t ∈ S, ((t.val : ℤ) + 1) := by
  unfold nu signOfSet
  have : ∀ j : Fin m, (if (if Fin.rev j ∈ S then (-1 : ℤ) else 1) = -1 then ((m : ℤ) - j) else 0)
      = if Fin.rev j ∈ S then ((((Fin.rev j).val : ℕ) : ℤ) + 1) else 0 := by
    intro j
    by_cases h : Fin.rev j ∈ S
    · simp only [h, if_true]; norm_num; omega
    · simp [h]
  rw [Finset.sum_congr rfl (fun j _ => this j)]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun j _ => Fin.rev j) (fun t _ => Fin.rev t) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simpa using hj
  · intro t ht; simpa using ht
  · intro j _; simp
  · intro t _; simp
  · intro j _; rfl

theorem ell_ofSet_eq_nu (S : Finset (Fin m)) : (ell (ofSet S) : ℤ) = nu (signOfSet S) := by
  rw [ell_ofSet, nu_signOfSet]; push_cast; rfl

/-- the manuscript's simple root attached to the Demazure-side node `i` -/
def msRoot (i : Fin m) : PRoot m :=
  if h : i.val + 1 < m then
    .inl ⟨(Fin.rev i, Fin.rev ⟨i.val + 1, h⟩), by
      show Fin.rev ⟨i.val + 1, h⟩ < Fin.rev i
      rw [Fin.rev_lt_rev]; exact Fin.mk_lt_of_lt_val (Nat.lt_succ_self _) |>.trans_le le_rfl⟩
  else .inr (.inr (Fin.rev i))

theorem pair_msRoot (i : Fin m) (μ : Lat m) : pair (castWt μ) (msRoot i) = ((cC i μ : ℤ) : ℚ) := by
  by_cases h : i.val + 1 < m
  · simp only [msRoot, h, dif_pos, pair_minus]
    rw [cC_apply_short i h]
    simp [castWt]
  · simp only [msRoot, h, dif_neg, not_false_eq_true, pair_long]
    rw [cC_apply_last i h]
    simp [castWt]

theorem rootVec_msRoot (i : Fin m) : rootVec (msRoot i) = castWt (alphaC i) := by
  funext s
  have hs := s.isLt
  have hi := i.isLt
  by_cases h : i.val + 1 < m
  · simp only [msRoot, h, dif_pos, rootVec, Pi.sub_apply, eps_apply, castWt, alphaC]
    split_ifs <;> simp_all [Fin.ext_iff, Fin.val_rev] <;> omega
  · simp only [msRoot, h, dif_neg, not_false_eq_true, rootVec, castWt, alphaC, Pi.smul_apply, eps_apply]
    split_ifs <;> simp_all [Fin.ext_iff, Fin.val_rev] <;> omega

/-- **The Demazure-side simple reflection is the manuscript's reflection in the corresponding simple root.** -/
theorem castWt_sL (i : Fin m) (μ : Lat m) :
    castWt ((simpleRO i).sL μ) = refl (msRoot i) (castWt μ) := by
  have : (simpleRO i).sL μ = μ - (cC i μ) • alphaC i := rfl
  rw [this, castWt_sub, castWt_zsmul, refl, pair_msRoot, rootVec_msRoot]

end DM3LG

open DM3LG in
#print axioms castWt_signOfSet
open DM3LG in
#print axioms ell_ofSet_eq_nu
open DM3LG in
#print axioms pair_msRoot
open DM3LG in
#print axioms rootVec_msRoot
open DM3LG in
#print axioms castWt_sL
