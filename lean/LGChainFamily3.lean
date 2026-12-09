import Mathlib
import LGChainFamily2

namespace DM3LG
open Finset

variable {m : ℕ} {Ω : Type*}

namespace StrFam
variable {R : RankOne m} {X : Finset Ω} {F E : Ω → Ω} {a : Ω → ℕ → ℤ} {n : ℕ} {wt : Ω → Lat m}
  (H : StrFam R X F E a n wt)
include H

/-- **Demazure recursion for a string-closed family with the first-segment dichotomy.** -/
theorem recursion (hα : R.α ≠ 0) (Q : Ω → Prop) [DecidablePred Q]
    (hdich : ∀ x ∈ tops X a n, Q x ∧ ∀ k, k ≤ (uh (a x) n).toNat → (Q (F^[k] x) ↔ (k = 0 ∨ Q (F x)))) :
    ∑ p ∈ X, eM (wt p) = R.D (∑ p ∈ X.filter Q, eM (wt p)) := by
  classical
  have hT : ∀ x ∈ tops X a n, x ∈ X ∧ minH (a x) n = 0 := fun x hx => by
    simpa [tops] using hx
  have hup : ∀ x ∈ tops X a n, 0 ≤ uh (a x) n := fun x hx => by
    have := minH_le (a x) n (le_refl n); have := (hT x hx).2; omega
  have hstr : ∀ x ∈ tops X a n, ∀ k ∈ range ((uh (a x) n).toNat + 1),
      wt (F^[k] x) = wt x - k • R.α := fun x hx k hk => by
    have hk' : (k : ℤ) ≤ uh (a x) n := by
      have := mem_range.mp hk; have := hup x hx; omega
    exact (H.iterF (hT x hx).1 (hT x hx).2 k hk').2.2
  rw [Finset.sum_filter, H.sum_strings (fun p => eM (wt p)),
    H.sum_strings (fun p => if Q p then eM (wt p) else 0)]
  have key := R.demazure_step_of_string_dichotomy hα (Finset.univ : Finset (tops X a n))
    (fun x => wt x.1) (fun x => (uh (a x.1) n).toNat)
    (fun x => by
      rw [H.hc x.1 (hT x.1 x.2).1]; exact (Int.toNat_of_nonneg (hup x.1 x.2)).symm)
    (fun x => Q (F x.1))
  simp only [Finset.univ_eq_attach, Finset.sum_attach] at key
  have e1 : ∑ x ∈ tops X a n, ∑ k ∈ range ((uh (a x) n).toNat + 1), eM (wt (F^[k] x))
      = ∑ x ∈ tops X a n, R.strChar (wt x) ((uh (a x) n).toNat) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    unfold RankOne.strChar
    exact Finset.sum_congr rfl (fun k hk => by rw [hstr x hx k hk])
  have e2 : ∑ x ∈ tops X a n, ∑ k ∈ range ((uh (a x) n).toNat + 1), (if Q (F^[k] x) then eM (wt (F^[k] x)) else 0)
      = ∑ x ∈ tops X a n, ∑ k ∈ range ((uh (a x) n).toNat + 1),
          (if (k = 0 ∨ Q (F x)) then eM (wt x - k • R.α) else 0) := by
    refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun k hk => ?_))
    have hk' : k ≤ (uh (a x) n).toNat := by have := mem_range.mp hk; omega
    rw [hstr x hx k hk]
    have := (hdich x hx).2 k hk'
    simp only [this]
  rw [e1, e2]
  have k1 := Finset.sum_attach (tops X a n) (fun x => R.strChar (wt x) ((uh (a x) n).toNat))
  have k2 := Finset.sum_attach (tops X a n)
    (fun x => ∑ k ∈ range ((uh (a x) n).toNat + 1), if (k = 0 ∨ Q (F x)) then eM (wt x - k • R.α) else 0)
  rw [k1, k2] at key
  exact key

end StrFam
end DM3LG
