import Mathlib
import LGUnitString
import LGStringDefect

/-!
# LGChainFamily — a family closed under lowering/raising decomposes into strings; Demazure recursion

Generic over a type `Ω` with operators `F E`, a unit-walk map `a : Ω → ℕ → ℤ`, weight `wt` and a rank-one
datum `R`.  The hypotheses of `StrFam` are exactly the facts proved for the concrete chain operators
(closure, `a ∘ F = fW ∘ a`, inverse, weight shift, endpoint).  The first-segment dichotomy is a separate
hypothesis `hdich`, discharged in the concrete model from `first_segment_const`.
-/
namespace DM3LG
open Finset

variable {m : ℕ} {Ω : Type*}

structure StrFam (R : RankOne m) (X : Finset Ω) (F E : Ω → Ω) (a : Ω → ℕ → ℤ) (n : ℕ) (wt : Ω → Lat m) : Prop where
  unit : ∀ p ∈ X, UnitW (a p) n
  Fcl : ∀ p ∈ X, CanF (a p) n → F p ∈ X
  Ecl : ∀ p ∈ X, CanE (a p) n → E p ∈ X
  Fa : ∀ p ∈ X, CanF (a p) n → a (F p) = fW (a p) n
  Ea : ∀ p ∈ X, CanE (a p) n → a (E p) = eW (a p) n
  EF : ∀ p ∈ X, CanF (a p) n → E (F p) = p
  FE : ∀ p ∈ X, CanE (a p) n → F (E p) = p
  wF : ∀ p ∈ X, CanF (a p) n → wt (F p) = wt p - R.α
  hc : ∀ p ∈ X, R.c (wt p) = uh (a p) n

namespace StrFam
variable {R : RankOne m} {X : Finset Ω} {F E : Ω → Ω} {a : Ω → ℕ → ℤ} {n : ℕ} {wt : Ω → Lat m}
  (H : StrFam R X F E a n wt)
include H

theorem iterF {x : Ω} (hx : x ∈ X) (h0 : minH (a x) n = 0) :
    ∀ k : ℕ, (k : ℤ) ≤ uh (a x) n →
      F^[k] x ∈ X ∧ a (F^[k] x) = fI n k (a x) ∧ wt (F^[k] x) = wt x - k • R.α := by
  intro k
  induction k with
  | zero => intro _; simp [hx, fI]
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hF : CanF (a (F^[k] x)) n := by
      rw [h2]; exact (canF_iff_of_top (H.unit x hx) h0 k (by omega)).mpr (by omega)
    rw [Function.iterate_succ_apply']
    refine ⟨H.Fcl _ h1 hF, ?_, ?_⟩
    · rw [H.Fa _ h1 hF, h2, fI_succ]
    · rw [H.wF _ h1 hF, h3, succ_nsmul]; abel

theorem iterE {p : Ω} (hp : p ∈ X) :
    ∀ k : ℕ, (k : ℤ) ≤ -minH (a p) n → E^[k] p ∈ X ∧ a (E^[k] p) = eI n k (a p) := by
  intro k
  induction k with
  | zero => intro _; simp [hp, eI]
  | succ k ih =>
    intro hk
    push_cast at hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hE : CanE (a (E^[k] p)) n := by
      rw [h2]; have := (eI_data (H.unit p hp) k (by omega)).2.1
      unfold CanE; omega
    rw [Function.iterate_succ_apply']
    refine ⟨H.Ecl _ h1 hE, ?_⟩
    rw [H.Ea _ h1 hE, h2, eI_succ]

theorem FE_iter {p : Ω} (hp : p ∈ X) :
    ∀ k : ℕ, (k : ℤ) ≤ -minH (a p) n → F^[k] (E^[k] p) = p := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    push_cast at hk
    obtain ⟨h1, h2⟩ := H.iterE hp k (by omega)
    have hE : CanE (a (E^[k] p)) n := by
      rw [h2]; have := (eI_data (H.unit p hp) k (by omega)).2.1
      unfold CanE; omega
    rw [Function.iterate_succ_apply' (f := E), Function.iterate_succ_apply (f := F), H.FE _ h1 hE]
    exact ih (by omega)

theorem EF_iter {x : Ω} (hx : x ∈ X) (h0 : minH (a x) n = 0) :
    ∀ k : ℕ, (k : ℤ) ≤ uh (a x) n → E^[k] (F^[k] x) = x := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := H.iterF hx h0 k (by omega)
    have hF : CanF (a (F^[k] x)) n := by
      rw [h2]; exact (canF_iff_of_top (H.unit x hx) h0 k (by omega)).mpr (by omega)
    rw [Function.iterate_succ_apply' (f := F), Function.iterate_succ_apply (f := E), H.EF _ h1 hF]
    exact ih (by omega)

end StrFam
end DM3LG
