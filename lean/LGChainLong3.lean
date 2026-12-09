import Mathlib
import LGChainShort

/-!
# LGChainLong3 — the Demazure recursion for admissible chains at the long node
-/
namespace DM3LG
open Finset

variable {m : ℕ}

/-- pair path of a chain -/
def pairsOf (p : ℕ → Finset ℕ) : ℕ → Finset ℕ × Finset ℕ := fun u => (p (2 * u), p (2 * u + 1))

def dL (x : Finset ℕ × Finset ℕ) : ℤ := 2 * aL x.1 x.2

def rL (x : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  if 1 ∉ x.1 ∧ 1 ∉ x.2 then (insert 1 x.1, insert 1 x.2)
  else if 1 ∈ x.1 ∧ 1 ∈ x.2 then (x.1.erase 1, x.2.erase 1) else x

lemma d_rL (x : Finset ℕ × Finset ℕ) : dL (rL x) = - dL x := by
  unfold rL dL
  split_ifs with h1 h2
  · have e1 : aL (insert 1 x.1) (insert 1 x.2) = -1 := aL_eq_neg_one.mpr ⟨by simp, by simp⟩
    have e2 : aL x.1 x.2 = 1 := aL_eq_one.mpr h1
    simp only [e1, e2]; norm_num
  · have e1 : aL (x.1.erase 1) (x.2.erase 1) = 1 := aL_eq_one.mpr ⟨by simp, by simp⟩
    have e2 : aL x.1 x.2 = -1 := aL_eq_neg_one.mpr h2
    simp only [e1, e2]; norm_num
  · have : aL x.1 x.2 = 0 := by
      unfold aL
      by_cases a : 1 ∈ x.1 <;> by_cases b : 1 ∈ x.2 <;> simp_all
    rw [this]; norm_num

lemma hgtL_eq (p : ℕ → Finset ℕ) (t : ℕ) : hgt dL (pairsOf p) t = 2 * uh (unitsL p) t := by
  unfold hgt uh unitsL pairsOf dL; rw [Finset.mul_sum]

lemma fstep_fCL (j : ℕ) (p : ℕ → Finset ℕ) (hF : CanF (unitsL p) j) :
    FStep dL rL j (pairsOf p) (pairsOf (fCL j p)) := by
  have hu := unitW_unitsL p j
  have hl := canF_lastMin_lt hu hF
  have hs := canF_step hu hF
  have hw := aL_eq_one.mp hs
  refine ⟨lastMin (unitsL p) j, lastMin (unitsL p) j + 1, 2 * minH (unitsL p) j,
    by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgtL_eq, (lastMin_spec (unitsL p) j).2]
  · intro t ht; rw [hgtL_eq]; have := minH_le (unitsL p) j ht; omega
  · intro t h1 h2; rw [hgtL_eq]; have := lastMin_gt (unitsL p) j h1 h2; omega
  · rw [hgtL_eq, uh_succ, (lastMin_spec (unitsL p) j).2]
    have h : unitsL p (lastMin (unitsL p) j) = 1 := hs
    rw [h]; ring
  · intro u
    unfold pairsOf fCL
    by_cases h : u = lastMin (unitsL p) j
    · subst h
      rw [if_pos ⟨le_refl _, Nat.lt_succ_self _⟩]
      unfold rL
      simp only []
      rw [if_pos hw]
      rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
    · rw [if_neg (by omega)]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

lemma fCL_junk {j : ℕ} {p : ℕ → Finset ℕ} (hF : CanF (unitsL p) j) (hj : ∀ v, 2 * j ≤ v → p v = ∅) :
    ∀ v, 2 * j ≤ v → fCL j p v = ∅ := by
  intro v hv
  have hl := canF_lastMin_lt (unitW_unitsL p j) hF
  unfold fCL
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hj v hv

lemma eCL_junk {j : ℕ} {p : ℕ → Finset ℕ} (hE : CanE (unitsL p) j) (hj : ∀ v, 2 * j ≤ v → p v = ∅) :
    ∀ v, 2 * j ≤ v → eCL j p v = ∅ := by
  intro v hv
  have h1 := canE_firstMin_pos hE
  have h2 := (firstMin_spec (unitsL p) j).1
  unfold eCL
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hj v hv

theorem strFam_long {j : ℕ} (i : Fin m) (hi : i.val + 1 = m) {κ : Finset ℕ} (hκ1 : 1 ∈ κ) :
    StrFam (simpleRO i) (chainX κ (2 * j)) (fCL j) (eCL j) unitsL j (wtC m j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _; exact unitW_unitsL p _
  · intro p hp hF
    rw [mem_chainX] at hp ⊢
    exact ⟨adm_fCL hp.1 hκ1 hF, fCL_junk hF hp.2⟩
  · intro p hp hE
    rw [mem_chainX] at hp ⊢
    exact ⟨adm_eCL hp.1 hE, eCL_junk hE hp.2⟩
  · intro p _ hF; exact unitsL_fCL j p hF
  · intro p _ hE; exact unitsL_eCL j p hE
  · intro p _ hF; exact eCL_fCL j p hF
  · intro p _ hE; exact fCL_eCL j p hE
  · intro p _ hF; exact wtC_fCL i hi p hF
  · intro p _; exact cC_wtC_long i hi p

open Classical in
lemma chainX_erase {j : ℕ} (hj : 1 ≤ j) {κ : Finset ℕ} (hκ1 : 1 ∈ κ) :
    chainX (κ.erase 1) (2 * j) = (chainX κ (2 * j)).filter (fun p => Cont (p 0) (κ.erase 1)) := by
  ext p
  simp only [mem_chainX, Finset.mem_filter, Adm]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, hjk⟩
    exact ⟨⟨⟨h1, fun hN => cont_trans (h2 hN) (cont_erase_self hκ1), h3, h4⟩, hjk⟩, h2 (by omega)⟩
  · rintro ⟨⟨⟨h1, h2, h3, h4⟩, hjk⟩, hc⟩
    exact ⟨⟨h1, fun _ => hc, h3, h4⟩, hjk⟩

open Classical in
/-- **Demazure recursion for admissible chains, long node.** -/
theorem char_long {j : ℕ} (hj : 1 ≤ j) (i : Fin m) (hi : i.val + 1 = m) {κ : Finset ℕ} (hκ1 : 1 ∈ κ) :
    ∑ p ∈ chainX κ (2 * j), eM (wtC m j p) =
      (simpleRO i).D (∑ p ∈ chainX (κ.erase 1) (2 * j), eM (wtC m j p)) := by
  have H := strFam_long (j := j) i hi hκ1
  rw [chainX_erase hj hκ1]
  refine H.recursion (alphaC_ne_zero i) (fun p => Cont (p 0) (κ.erase 1)) ?_
  intro x hx
  have hx' : x ∈ chainX κ (2 * j) ∧ minH (unitsL x) j = 0 := by simpa [StrFam.tops] using hx
  obtain ⟨hxX, h0⟩ := hx'
  have hA := (mem_chainX.mp hxX).1
  have hu := unitW_unitsL x j
  have htop : Cont (x 0) (κ.erase 1) := by
    have hc0 : Cont (x 0) κ := hA.2.1 (by omega)
    have h1 := minH_le (unitsL x) j (show 1 ≤ j by omega)
    have h2 : uh (unitsL x) 1 = aL (x 0) (x 1) := by simp [uh, unitsL]
    have h3 : 0 ≤ aL (x 0) (x 1) := by omega
    have hn1 : 1 ∉ x 0 := by
      intro h
      have h' : 1 ∈ x 1 := by simpa using pair_not_yes_no hA (u := 0) (by omega) (by simpa using h)
      unfold aL at h3; simp [h, h'] at h3
    exact lower_one (hA.1 0 (by omega)) hn1 hκ1 hc0
  refine ⟨htop, ?_⟩
  have hP : ∀ k, k < (uh (unitsL x) j).toNat →
      FStep dL rL j (pairsOf ((fCL j)^[k] x)) (pairsOf ((fCL j)^[k + 1] x)) := by
    intro k hk
    have hkz : (k : ℤ) < uh (unitsL x) j := by omega
    obtain ⟨_, h2, _⟩ := H.iterF hxX h0 k (by omega)
    have hF : CanF (unitsL ((fCL j)^[k] x)) j := by
      rw [h2]; exact (canF_iff_of_top hu h0 k (by omega)).mpr hkz
    rw [Function.iterate_succ_apply']
    exact fstep_fCL j _ hF
  intro k hk
  exact dichotomy_of_first_segment d_rL (show 1 ≤ j by omega) (fun k => pairsOf ((fCL j)^[k] x)) hP
    (fun σ => Cont σ.1 (κ.erase 1)) htop k hk

end DM3LG
#print axioms DM3LG.char_long
