import Mathlib
import LGStringDefect

/-!
# LGWalk — discrete half-step walks, the Littelmann lowering relation, the first-segment lemma

Abstract setting (no admissibility, no Bruhat order, nothing about Schubert varieties is encoded here):
segments live in a type `S` with a height step `d : S → ℤ` and a reflection `r : S → S` with `d (r x) = - d x`.
A *path* of length `N` is `p : ℕ → S` (segments `p 0, …, p (N-1)`), its height is `hgt p t = Σ_{v<t} d (p v)`.
`FStep` is Littelmann's lowering operator `f_α` in relation form: with `mn` the minimum of the height,
`t0` a time at which it is attained with all later heights strictly larger, and `t1` a time with height
`mn + 2`, the segments in `[t0, t1)` are reflected.  (The relation is more permissive than the function `f_α`,
so every theorem below holds for `f_α` itself.)

Proved here:  heights never increase under `FStep`; the first segment can only change if the whole height
profile is strictly positive on `(0,N]`; along any `FStep`-chain the first segment is constant from step 1 on.
-/
namespace DM3LG
open Finset

section walk
variable {S : Type*} (d : S → ℤ) (r : S → S)

/-- height function of a path -/
def hgt (p : ℕ → S) (t : ℕ) : ℤ := ∑ v ∈ range t, d (p v)

/-- Littelmann's lowering step in relation form -/
def FStep (N : ℕ) (p q : ℕ → S) : Prop :=
  ∃ (t0 t1 : ℕ) (mn : ℤ), t0 < t1 ∧ t1 ≤ N ∧ hgt d p t0 = mn ∧ (∀ t, t ≤ N → mn ≤ hgt d p t) ∧
    (∀ t, t0 < t → t ≤ N → mn < hgt d p t) ∧ hgt d p t1 = mn + 2 ∧
    (∀ v, q v = if t0 ≤ v ∧ v < t1 then r (p v) else p v)

variable {d r}

lemma hgt_zero (p : ℕ → S) : hgt d p 0 = 0 := by simp [hgt]

lemma hgt_one (p : ℕ → S) : hgt d p 1 = d (p 0) := by simp [hgt]

lemma hgt_succ (p : ℕ → S) (t : ℕ) : hgt d p (t + 1) = hgt d p t + d (p t) := by
  simp [hgt, sum_range_succ]

/-- the height of the reflected path -/
lemma hgt_reflect (hr : ∀ x, d (r x) = - d x) (p q : ℕ → S) (t0 t1 : ℕ)
    (hq : ∀ v, q v = if t0 ≤ v ∧ v < t1 then r (p v) else p v) (hlt : t0 < t1) :
    ∀ t, hgt d q t = hgt d p t - 2 * (hgt d p (max t0 (min t t1)) - hgt d p t0) := by
  intro t
  induction t with
  | zero =>
    have : max t0 (min 0 t1) = t0 := by omega
    rw [this]; simp [hgt_zero]
  | succ t ih =>
    rw [hgt_succ, ih, hq t]
    by_cases hrun : t0 ≤ t ∧ t < t1
    · have h1 : max t0 (min (t + 1) t1) = t + 1 := by omega
      have h2 : max t0 (min t t1) = t := by omega
      rw [h1, h2, hgt_succ, if_pos hrun, hr]; ring
    · rw [if_neg hrun]
      have h1 : max t0 (min (t + 1) t1) = max t0 (min t t1) := by omega
      rw [h1, hgt_succ]; ring

/-- heights never increase under `FStep` -/
lemma fstep_hgt_le (hr : ∀ x, d (r x) = - d x) {N : ℕ} {p q : ℕ → S} (h : FStep d r N p q) :
    ∀ t, t ≤ N → hgt d q t ≤ hgt d p t := by
  obtain ⟨t0, t1, mn, hlt, hN, h0, hmin, -, -, hq⟩ := h
  intro t ht
  rw [hgt_reflect hr p q t0 t1 hq hlt t]
  have hu : max t0 (min t t1) ≤ N := by omega
  have := hmin _ hu
  linarith

/-- if the first segment changes, the height profile is strictly positive on `(0,N]` -/
lemma fstep_change (hr : ∀ x, d (r x) = - d x) {N : ℕ} {p q : ℕ → S} (h : FStep d r N p q)
    (hq0 : q 0 ≠ p 0) :
    (∀ t, 0 < t → t ≤ N → 0 < hgt d p t) ∧ q 0 = r (p 0) := by
  obtain ⟨t0, t1, mn, hlt, hN, h0, hmin, hstrict, -, hq⟩ := h
  have h00 := hq 0
  by_cases hrun : t0 ≤ 0 ∧ 0 < t1
  · rw [if_pos hrun] at h00
    have ht0 : t0 = 0 := by omega
    subst ht0
    have hmn : mn = 0 := by rw [← h0]; exact hgt_zero p
    refine ⟨fun t ht htN => ?_, h00⟩
    have := hstrict t ht htN
    omega
  · rw [if_neg hrun] at h00
    exact absurd h00 hq0

/-- conversely a strictly positive profile forces the first segment to be reflected -/
lemma fstep_flip_of_pos {N : ℕ} {p q : ℕ → S} (h : FStep d r N p q)
    (hpos : ∀ t, 0 < t → t ≤ N → 0 < hgt d p t) : q 0 = r (p 0) := by
  obtain ⟨t0, t1, mn, hlt, hN, h0, hmin, hstrict, -, hq⟩ := h
  have ht0 : t0 = 0 := by
    by_contra hne
    have h1 := hpos t0 (by omega) (by omega)
    have h2 := hmin 0 (by omega)
    rw [hgt_zero] at h2
    omega
  have : t0 ≤ 0 ∧ 0 < t1 := ⟨by omega, by omega⟩
  rw [hq 0, if_pos this]

/-- heights decrease along a chain -/
lemma chain_hgt_le (hr : ∀ x, d (r x) = - d x) {N L : ℕ} (P : ℕ → ℕ → S)
    (hP : ∀ k, k < L → FStep d r N (P k) (P (k + 1))) :
    ∀ k, k ≤ L → ∀ i, i ≤ k → ∀ t, t ≤ N → hgt d (P k) t ≤ hgt d (P i) t := by
  intro k
  induction k with
  | zero =>
    intro _ i hi t _
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    intro hk i hi t ht
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · have h1 := fstep_hgt_le hr (hP k (by omega)) t ht
      exact le_trans h1 (ih (by omega) i (by omega) t ht)
    · have : i = k + 1 := by omega
      subst this; exact le_rfl

/-- **First-segment lemma.**  Along an `FStep`-chain the first segment can change only at the first step. -/
theorem first_segment (hr : ∀ x, d (r x) = - d x) {N L : ℕ} (hN : 1 ≤ N) (P : ℕ → ℕ → S)
    (hP : ∀ k, k < L → FStep d r N (P k) (P (k + 1))) :
    ∀ k, 1 ≤ k → k < L → P (k + 1) 0 = P k 0 := by
  intro k hk1 hkL
  by_contra hne
  obtain ⟨hpos, -⟩ := fstep_change hr (hP k hkL) hne
  -- the profile of `P 0` dominates that of `P k`, hence is positive
  have hpos0 : ∀ t, 0 < t → t ≤ N → 0 < hgt d (P 0) t := by
    intro t ht htN
    have := chain_hgt_le hr P hP k (by omega) 0 (by omega) t htN
    have := hpos t ht htN
    omega
  have hflip := fstep_flip_of_pos (hP 0 (by omega)) hpos0
  have hd0 : 0 < d (P 0 0) := by
    have := hpos0 1 (by omega) hN
    rwa [hgt_one] at this
  have hd1 : d (P 1 0) < 0 := by rw [hflip, hr]; omega
  have hk := chain_hgt_le hr P hP k (by omega) 1 hk1 1 hN
  have hk' := hpos 1 (by omega) hN
  simp only [hgt_one] at hk hk'
  omega

/-- constant first segment from step 1 on -/
theorem first_segment_const (hr : ∀ x, d (r x) = - d x) {N L : ℕ} (hN : 1 ≤ N) (P : ℕ → ℕ → S)
    (hP : ∀ k, k < L → FStep d r N (P k) (P (k + 1))) :
    ∀ k, 1 ≤ k → k ≤ L → P k 0 = P 1 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; rfl
  | succ k hk ih =>
    intro hkL
    rw [first_segment hr hN P hP k hk (by omega), ih (by omega)]

end walk
end DM3LG

#print axioms DM3LG.first_segment
#print axioms DM3LG.first_segment_const
