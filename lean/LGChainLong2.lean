import Mathlib
import LGChainLong

/-!
# LGChainLong2 — Lemma 3 at the long node: lowering and raising preserve admissible chains

The lowering operator needs `1 ∈ κ` (the long node is a descent of `κ`); the raising operator needs nothing.
The hypotheses on the chain are only `Adm κ (2j) p` and the applicability condition of the unit walk.
-/
namespace DM3LG
open Finset

lemma pair_not_yes_no {κ : Finset ℕ} {N : ℕ} {p : ℕ → Finset ℕ} (hA : Adm κ N p) {u : ℕ} (hu : 2 * u + 1 < N)
    (h : 1 ∈ p (2 * u)) : 1 ∈ p (2 * u + 1) := by
  have hc := hA.2.2.1 (2 * u) hu
  have hk := hA.2.2.2 u hu
  exact parity_one (p (2 * u + 1)) (p (2 * u)) (hA.1 _ hu) (hA.1 _ (by omega)) hc hk.symm h

/-- **Lemma 3 (long node, lowering).** -/
theorem adm_fCL {κ : Finset ℕ} {j : ℕ} {p : ℕ → Finset ℕ} (hA : Adm κ (2 * j) p) (hκ1 : 1 ∈ κ)
    (hF : CanF (unitsL p) j) : Adm κ (2 * j) (fCL j p) := by
  have hu := unitW_unitsL p j
  have hs := canF_step hu hF
  have hl := canF_lastMin_lt hu hF
  set w := lastMin (unitsL p) j with hw
  have h1 : 1 ∉ p (2 * w) ∧ 1 ∉ p (2 * w + 1) := aL_eq_one.mp hs
  have hρ : 1 ∈ prv κ p (2 * w) := by
    unfold prv
    split_ifs with h0
    · exact hκ1
    · by_contra hn
      have e : 2 * w - 1 = 2 * (w - 1) + 1 := by omega
      rw [e] at hn
      have hle := minH_le (unitsL p) j (show w - 1 ≤ j by omega)
      have h2 : uh (unitsL p) w = minH (unitsL p) j := (lastMin_spec (unitsL p) j).2
      have e2 : w - 1 + 1 = w := by omega
      have h3 := uh_succ (unitsL p) (w - 1)
      rw [e2] at h3
      have h4 : unitsL p (w - 1) ≤ 0 := by omega
      unfold unitsL aL at h4
      rw [if_neg hn] at h4
      have h5 : 1 ∈ p (2 * (w - 1)) := by
        by_contra h6; rw [if_neg h6] at h4; omega
      exact hn (pair_not_yes_no hA (by omega) h5)
  show Adm κ (2 * j) (Function.update (Function.update p (2 * w) (insert 1 (p (2 * w)))) (2 * w + 1)
    (insert 1 (p (2 * w + 1))))
  have hp0 : ∀ x ∈ p (2 * w), 1 ≤ x := hA.1 _ (by omega)
  have hp1 : ∀ x ∈ p (2 * w + 1), 1 ≤ x := hA.1 _ (by omega)
  have hσ1 : Cont (insert 1 (p (2 * w))) (prv κ p (2 * w)) :=
    raise_one hp0 h1.1 hρ (adm_prv hA (by omega))
  refine adm_update2 hA (by omega) ?_ ?_ hσ1 ?_ ?_ ?_
  · intro x hx; rcases mem_insert.mp hx with rfl | hx; exacts [le_rfl, hp0 x hx]
  · intro x hx; rcases mem_insert.mp hx with rfl | hx; exacts [le_rfl, hp1 x hx]
  · exact cont_insert_both (hA.2.2.1 (2 * w) (by omega)) h1.2 h1.1
  · intro h2
    exact cont_trans (hA.2.2.1 (2 * w + 1) (by omega)) (cont_self_insert h1.2)
  · rw [card_insert_of_notMem (by simpa using h1.1), card_insert_of_notMem (by simpa using h1.2),
      hA.2.2.2 w (by omega)]

/-- **Lemma 3 (long node, raising).** -/
theorem adm_eCL {κ : Finset ℕ} {j : ℕ} {p : ℕ → Finset ℕ} (hA : Adm κ (2 * j) p)
    (hE : CanE (unitsL p) j) : Adm κ (2 * j) (eCL j p) := by
  have hu := unitW_unitsL p j
  have hs := canE_step hu hE
  have hfm := canE_firstMin_pos hE
  have hfn := (firstMin_spec (unitsL p) j).1
  set w := firstMin (unitsL p) j - 1 with hw
  have h1 : 1 ∈ p (2 * w) ∧ 1 ∈ p (2 * w + 1) := aL_eq_neg_one.mp hs
  show Adm κ (2 * j) (Function.update (Function.update p (2 * w) ((p (2 * w)).erase 1)) (2 * w + 1)
    ((p (2 * w + 1)).erase 1))
  have hp0 : ∀ x ∈ p (2 * w), 1 ≤ x := hA.1 _ (by omega)
  have hp1 : ∀ x ∈ p (2 * w + 1), 1 ≤ x := hA.1 _ (by omega)
  refine adm_update2 hA (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx; exact hp0 x (mem_of_mem_erase hx)
  · intro x hx; exact hp1 x (mem_of_mem_erase hx)
  · exact cont_trans (cont_erase_self h1.1) (adm_prv hA (by omega))
  · exact cont_erase_both (hA.2.2.1 (2 * w) (by omega)) h1.2 h1.1
  · intro h2
    -- the next pair is not a down pair because `w+1` is a first minimum
    have hnot : 1 ∉ p (2 * w + 2) := by
      intro hin
      have hp : 1 ∈ p (2 * (w + 1) + 1) := pair_not_yes_no hA (u := w + 1) (by omega) (by
        have : 2 * (w + 1) = 2 * w + 2 := by omega
        rw [this]; exact hin)
      have h2' : uh (unitsL p) (w + 1) = minH (unitsL p) j := by
        have h0 := (firstMin_spec (unitsL p) j).2
        have e : firstMin (unitsL p) j = w + 1 := by omega
        rw [e] at h0; exact h0
      have h3 := minH_le (unitsL p) j (show w + 1 + 1 ≤ j by omega)
      have h4 := uh_succ (unitsL p) (w + 1)
      have h5 : 0 ≤ unitsL p (w + 1) := by omega
      unfold unitsL aL at h5
      have e3 : 2 * (w + 1) = 2 * w + 2 := by omega
      rw [e3] at h5 hp
      rw [if_pos hin, if_pos hp] at h5
      omega
    exact lower_one (hA.1 _ h2) hnot h1.2 (hA.2.2.1 (2 * w + 1) h2)
  · have e1 : (p (2 * w)).card = (p (2 * w + 1)).card := hA.2.2.2 w (by omega)
    rw [card_erase_of_mem h1.1, card_erase_of_mem h1.2, e1]

end DM3LG

#print axioms DM3LG.adm_fCL
#print axioms DM3LG.adm_eCL
