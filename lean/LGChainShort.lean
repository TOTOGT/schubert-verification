import Mathlib
import LGChainSet
import LGWalkDichotomy

/-!
# LGChainShort — the Demazure recursion for admissible chains at a short node
-/
namespace DM3LG
open Finset

variable {m : ℕ}

def rS (q : ℕ) (σ : Finset ℕ) : Finset ℕ :=
  if q ∈ σ ∧ q + 1 ∉ σ then flipUp q σ else if q ∉ σ ∧ q + 1 ∈ σ then flipDown q σ else σ

lemma d_rS (q : ℕ) (σ : Finset ℕ) : 2 * stepS q (rS q σ) = - (2 * stepS q σ) := by
  unfold rS
  split_ifs with h1 h2
  · have e1 : stepS q (flipUp q σ) = -1 := stepS_eq_neg_one.mpr ⟨by simp [flipUp], by simp [flipUp]⟩
    have e2 : stepS q σ = 1 := stepS_eq_one.mpr h1
    rw [e1, e2]; norm_num
  · have e1 : stepS q (flipDown q σ) = 1 := stepS_eq_one.mpr ⟨by simp [flipDown], by simp [flipDown]⟩
    have e2 : stepS q σ = -1 := stepS_eq_neg_one.mpr h2
    rw [e1, e2]; norm_num
  · have : stepS q σ = 0 := by
      unfold stepS
      by_cases a : q ∈ σ <;> by_cases b : q + 1 ∈ σ <;> simp_all
    rw [this]; norm_num

lemma hgt_eq (q : ℕ) (p : ℕ → Finset ℕ) (t : ℕ) :
    hgt (fun σ => 2 * stepS q σ) p t = 2 * uh (unitsS q p) t := by
  unfold hgt uh unitsS; rw [Finset.mul_sum]

lemma fstep_fCS (q N : ℕ) (p : ℕ → Finset ℕ) (hF : CanF (unitsS q p) N) :
    FStep (fun σ => 2 * stepS q σ) (rS q) N p (fCS q N p) := by
  have hu := unitW_unitsS q p N
  have hl := canF_lastMin_lt hu hF
  have hs := canF_step hu hF
  have hw : q ∈ p (lastMin (unitsS q p) N) ∧ q + 1 ∉ p (lastMin (unitsS q p) N) := stepS_eq_one.mp hs
  refine ⟨lastMin (unitsS q p) N, lastMin (unitsS q p) N + 1, 2 * minH (unitsS q p) N,
    by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgt_eq, (lastMin_spec (unitsS q p) N).2]
  · intro t ht; rw [hgt_eq]; have := minH_le (unitsS q p) N ht; omega
  · intro t h1 h2; rw [hgt_eq]; have := lastMin_gt (unitsS q p) N h1 h2; omega
  · rw [hgt_eq, uh_succ, (lastMin_spec (unitsS q p) N).2]
    have h : unitsS q p (lastMin (unitsS q p) N) = 1 := hs
    rw [h]; ring
  · intro v
    show Function.update p (lastMin (unitsS q p) N) (flipUp q (p (lastMin (unitsS q p) N))) v = _
    by_cases h : v = lastMin (unitsS q p) N
    · subst h
      rw [Function.update_self, if_pos ⟨le_refl _, Nat.lt_succ_self _⟩]
      unfold rS; rw [if_pos hw]
    · rw [Function.update_of_ne h, if_neg]
      intro ⟨h1, h2⟩; omega


/-! ### the string family -/

lemma fCS_junk {q N : ℕ} {p : ℕ → Finset ℕ} (hF : CanF (unitsS q p) N) (hj : ∀ v, N ≤ v → p v = ∅) :
    ∀ v, N ≤ v → fCS q N p v = ∅ := by
  intro v hv
  have hl := canF_lastMin_lt (unitW_unitsS q p N) hF
  unfold fCS
  rw [Function.update_of_ne (by omega)]; exact hj v hv

lemma eCS_junk {q N : ℕ} {p : ℕ → Finset ℕ} (hE : CanE (unitsS q p) N) (hj : ∀ v, N ≤ v → p v = ∅) :
    ∀ v, N ≤ v → eCS q N p v = ∅ := by
  intro v hv
  have h1 := canE_firstMin_pos hE
  have h2 := (firstMin_spec (unitsS q p) N).1
  unfold eCS
  rw [Function.update_of_ne (by omega)]; exact hj v hv

theorem strFam_short {j q : ℕ} (i : Fin m) (hi : i.val + 1 < m) (hq : q = m - i.val - 1)
    {κ : Finset ℕ} (hκ1 : q + 1 ∈ κ) (hκ0 : q ∉ κ) :
    StrFam (simpleRO i) (chainX κ (2 * j)) (fCS q (2 * j)) (eCS q (2 * j)) (unitsS q) (2 * j) (wtC m j) := by
  have hq1 : 1 ≤ q := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _; exact unitW_unitsS q p _
  · intro p hp hF
    rw [mem_chainX] at hp ⊢
    exact ⟨adm_fCS hq1 hp.1 hκ1 hκ0 hF, fCS_junk hF hp.2⟩
  · intro p hp hE
    rw [mem_chainX] at hp ⊢
    exact ⟨adm_eCS hq1 hp.1 hE, eCS_junk hE hp.2⟩
  · intro p _ hF; exact unitsS_fCS q _ p hF
  · intro p _ hE; exact unitsS_eCS q _ p hE
  · intro p _ hF; exact eCS_fCS q _ p hF
  · intro p _ hE; exact fCS_eCS q _ p hE
  · intro p _ hF; subst hq; exact wtC_fCS i hi p hF
  · intro p _; subst hq; exact cC_wtC_short i hi p

open Classical in
lemma chainX_flipDown {j q : ℕ} (hj : 1 ≤ j) {κ : Finset ℕ} (hκ1 : q + 1 ∈ κ) (hκ0 : q ∉ κ) :
    chainX (flipDown q κ) (2 * j) = (chainX κ (2 * j)).filter (fun p => Cont (p 0) (flipDown q κ)) := by
  classical
  ext p
  simp only [mem_chainX, Finset.mem_filter, Adm]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, hjk⟩
    exact ⟨⟨⟨h1, fun hN => cont_trans (h2 hN) (cont_flipDown q hκ0 hκ1), h3, h4⟩, hjk⟩, h2 (by omega)⟩
  · rintro ⟨⟨⟨h1, h2, h3, h4⟩, hjk⟩, hc⟩
    exact ⟨⟨h1, fun _ => hc, h3, h4⟩, hjk⟩

open Classical in
/-- **Demazure recursion for admissible chains, short node.** -/
theorem char_short {j q : ℕ} (hj : 1 ≤ j) (i : Fin m) (hi : i.val + 1 < m) (hq : q = m - i.val - 1)
    {κ : Finset ℕ} (hκ1 : q + 1 ∈ κ) (hκ0 : q ∉ κ) :
    ∑ p ∈ chainX κ (2 * j), eM (wtC m j p) =
      (simpleRO i).D (∑ p ∈ chainX (flipDown q κ) (2 * j), eM (wtC m j p)) := by
  classical
  have H := strFam_short (j := j) i hi hq hκ1 hκ0
  rw [chainX_flipDown hj hκ1 hκ0]
  refine H.recursion (alphaC_ne_zero i) (fun p => Cont (p 0) (flipDown q κ)) ?_
  intro x hx
  have hx' : x ∈ chainX κ (2 * j) ∧ minH (unitsS q x) (2 * j) = 0 := by simpa [StrFam.tops] using hx
  obtain ⟨hxX, h0⟩ := hx'
  have hA := (mem_chainX.mp hxX).1
  have hu := unitW_unitsS q x (2 * j)
  have htop : Cont (x 0) (flipDown q κ) := by
    have hc0 : Cont (x 0) κ := hA.2.1 (by omega)
    have h1 := minH_le (unitsS q x) (2 * j) (show 1 ≤ 2 * j by omega)
    have h2 : uh (unitsS q x) 1 = stepS q (x 0) := by simp [uh, unitsS]
    have h3 : 0 ≤ stepS q (x 0) := by omega
    have hd := stepS_ge_zero.mp h3
    exact lifting κ (x 0) q hκ1 hκ0 hc0 (fun ⟨a, b⟩ => hd ⟨b, a⟩)
  refine ⟨htop, ?_⟩
  have hP : ∀ k, k < (uh (unitsS q x) (2 * j)).toNat →
      FStep (fun σ => 2 * stepS q σ) (rS q) (2 * j) ((fCS q (2 * j))^[k] x) ((fCS q (2 * j))^[k + 1] x) := by
    intro k hk
    have hkz : (k : ℤ) < uh (unitsS q x) (2 * j) := by omega
    obtain ⟨_, h2, _⟩ := H.iterF hxX h0 k (by omega)
    have hF : CanF (unitsS q ((fCS q (2 * j))^[k] x)) (2 * j) := by
      rw [h2]; exact (canF_iff_of_top hu h0 k (by omega)).mpr hkz
    rw [Function.iterate_succ_apply']
    exact fstep_fCS q (2 * j) _ hF
  have hr : ∀ σ, (fun σ => 2 * stepS q σ) (rS q σ) = - (fun σ => 2 * stepS q σ) σ := fun σ => d_rS q σ
  intro k hk
  exact dichotomy_of_first_segment hr (show 1 ≤ 2 * j by omega) (fun k => (fCS q (2 * j))^[k] x) hP
    (fun σ => Cont σ (flipDown q κ)) htop k hk

end DM3LG
#print axioms DM3LG.char_short
