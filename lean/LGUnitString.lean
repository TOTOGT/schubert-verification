import Mathlib
import LGUnitWalk

/-!
# LGUnitString — string structure of unit walks

For a unit walk `a` of length `n`: the iterates `fW^k` of a top walk (`minH = 0`) are defined exactly for
`k ≤ uh a n` (string length `= uh a n`), the minimum after `k` steps is `-k`; every walk is
`fW^d` of a unique top walk `eW^d a` with `d = -minH a`, and `(top, depth)` determines the walk.
-/
namespace DM3LG
open Finset

variable {a : ℕ → ℤ} {n : ℕ}

noncomputable abbrev fI (n : ℕ) (k : ℕ) (a : ℕ → ℤ) : ℕ → ℤ := (fun x => fW x n)^[k] a
noncomputable abbrev eI (n : ℕ) (k : ℕ) (a : ℕ → ℤ) : ℕ → ℤ := (fun x => eW x n)^[k] a

lemma fI_succ (n k : ℕ) (a : ℕ → ℤ) : fI n (k + 1) a = fW (fI n k a) n := by
  unfold fI; rw [Function.iterate_succ_apply']

lemma eI_succ (n k : ℕ) (a : ℕ → ℤ) : eI n (k + 1) a = eW (eI n k a) n := by
  unfold eI; rw [Function.iterate_succ_apply']

/-- the lowering iterates of a top walk -/
theorem fI_data (hu : UnitW a n) (h0 : minH a n = 0) :
    ∀ k : ℕ, (k : ℤ) ≤ uh a n → UnitW (fI n k a) n ∧ minH (fI n k a) n = -(k : ℤ) ∧ uh (fI n k a) n = uh a n - 2 * k := by
  intro k
  induction k with
  | zero => intro _; simp [fI, hu, h0]
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hF : CanF (fI n k a) n := by unfold CanF; rw [h2, h3]; omega
    rw [fI_succ]
    refine ⟨unit_fW h1 hF, ?_, ?_⟩
    · rw [minH_fW h1 hF, h2]; push_cast; ring
    · rw [uh_n_fW h1 hF, h3]; push_cast; ring

/-- the string through a top walk has length exactly `uh a n`: `fW` is defined at every step before, and not at the end -/
theorem canF_iff_of_top (hu : UnitW a n) (h0 : minH a n = 0) (k : ℕ) (hk : (k : ℤ) ≤ uh a n) :
    CanF (fI n k a) n ↔ (k : ℤ) < uh a n := by
  obtain ⟨h1, h2, h3⟩ := fI_data hu h0 k hk
  unfold CanF; rw [h2, h3]; omega

/-- raising iterates -/
theorem eI_data (hu : UnitW a n) :
    ∀ k : ℕ, (k : ℤ) ≤ -minH a n → UnitW (eI n k a) n ∧ minH (eI n k a) n = minH a n + k ∧
      uh (eI n k a) n = uh a n + 2 * k := by
  intro k
  induction k with
  | zero => intro _; simp [eI, hu]
  | succ k ih =>
    intro hk
    push_cast at hk
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hE : CanE (eI n k a) n := by unfold CanE; rw [h2]; omega
    rw [eI_succ]
    refine ⟨unit_eW h1 hE, ?_, ?_⟩
    · rw [minH_eW h1 hE, h2]; push_cast; ring
    · rw [uh_n_eW h1 hE, h3]; push_cast; ring

/-- `f^k ∘ e^k = id` up to the depth -/
theorem fI_eI (hu : UnitW a n) : ∀ k : ℕ, (k : ℤ) ≤ -minH a n → fI n k (eI n k a) = a := by
  intro k
  induction k with
  | zero => intro _; simp [fI, eI]
  | succ k ih =>
    intro hk
    push_cast at hk
    obtain ⟨h1, h2, h3⟩ := eI_data hu k (by omega)
    have hE : CanE (eI n k a) n := by unfold CanE; rw [h2]; omega
    have : fI n (k + 1) (eI n (k + 1) a) = fI n k (eI n k a) := by
      rw [eI_succ]; unfold fI
      rw [Function.iterate_succ_apply, fW_eW h1 hE]
    rw [this]; exact ih (by omega)

/-- `e^k ∘ f^k = id` along a string -/
theorem eI_fI (hu : UnitW a n) (h0 : minH a n = 0) :
    ∀ k : ℕ, (k : ℤ) ≤ uh a n → eI n k (fI n k a) = a := by
  intro k
  induction k with
  | zero => intro _; simp [fI, eI]
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := fI_data hu h0 k (by omega)
    have hF : CanF (fI n k a) n := by unfold CanF; rw [h2, h3]; omega
    rw [fI_succ]
    unfold eI
    rw [Function.iterate_succ_apply, eW_fW h1 hF]
    exact ih (by omega)

/-- top of a walk after `d = -minH` raisings -/
theorem top_of (hu : UnitW a n) : UnitW (eI n (-minH a n).toNat a) n ∧ minH (eI n (-minH a n).toNat a) n = 0 := by
  have hd : ((-minH a n).toNat : ℤ) = -minH a n := Int.toNat_of_nonneg (by have := minH_nonpos a n; omega)
  obtain ⟨h1, h2, _⟩ := eI_data hu (-minH a n).toNat (by omega)
  refine ⟨h1, ?_⟩
  rw [h2, hd]; ring

/-- uniqueness of the string decomposition: `(b,k)` with `b` top, `k ≤ uh b n`, and `fI k b = a` are determined by `a` -/
theorem string_unique {b c : ℕ → ℤ} {k l : ℕ} (hb : UnitW b n) (hb0 : minH b n = 0) (hk : (k : ℤ) ≤ uh b n)
    (hc : UnitW c n) (hc0 : minH c n = 0) (hl : (l : ℤ) ≤ uh c n) (h : fI n k b = fI n l c) : b = c ∧ k = l := by
  obtain ⟨_, hm1, _⟩ := fI_data hb hb0 k hk
  obtain ⟨_, hm2, _⟩ := fI_data hc hc0 l hl
  have hkl : k = l := by rw [h] at hm1; omega
  subst hkl
  refine ⟨?_, rfl⟩
  calc b = eI n k (fI n k b) := (eI_fI hb hb0 k hk).symm
    _ = eI n k (fI n k c) := by rw [h]
    _ = c := eI_fI hc hc0 k hl

end DM3LG

#print axioms DM3LG.canF_iff_of_top
#print axioms DM3LG.string_unique
