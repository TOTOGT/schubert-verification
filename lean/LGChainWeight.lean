import Mathlib
import LGChainLong2
import LGDemazure

/-!
# LGChainWeight — inverses, weights and endpoints for the concrete chain operators

`cnt x N p = #{v < N : x ∈ p v}`, `wtC j p i = j - cnt (m - i) (2 j) p` (the manuscript's weight).
We prove `e∘f = id`, `f∘e = id` at both node types, the weight shifts `-α_i`, and `⟨wt, α_i^∨⟩ = height`.
-/
namespace DM3LG
open Finset

def cnt (x N : ℕ) (p : ℕ → Finset ℕ) : ℤ := ∑ v ∈ range N, if x ∈ p v then 1 else 0

noncomputable def wtC (m j : ℕ) (p : ℕ → Finset ℕ) : Lat m := fun i => (j : ℤ) - cnt (m - i.val) (2 * j) p

/-! ### chain-level inverses -/

theorem eCS_fCS (q N : ℕ) (p : ℕ → Finset ℕ) (hF : CanF (unitsS q p) N) : eCS q N (fCS q N p) = p := by
  have hu := unitW_unitsS q p N
  have h1 := unitsS_fCS q N p hF
  have h2 : q ∈ p (lastMin (unitsS q p) N) ∧ q + 1 ∉ p (lastMin (unitsS q p) N) :=
    stepS_eq_one.mp (canF_step hu hF)
  have hf : fCS q N p = Function.update p (lastMin (unitsS q p) N) (flipUp q (p (lastMin (unitsS q p) N))) := rfl
  unfold eCS
  rw [h1, firstMin_fW hu hF]
  simp only [Nat.add_sub_cancel]
  rw [hf, Function.update_self, Function.update_idem, flipDown_flipUp q h2.1 h2.2, Function.update_eq_self]

theorem fCS_eCS (q N : ℕ) (p : ℕ → Finset ℕ) (hE : CanE (unitsS q p) N) : fCS q N (eCS q N p) = p := by
  have hu := unitW_unitsS q p N
  have h1 := unitsS_eCS q N p hE
  have h2 : q ∉ p (firstMin (unitsS q p) N - 1) ∧ q + 1 ∈ p (firstMin (unitsS q p) N - 1) :=
    stepS_eq_neg_one.mp (canE_step hu hE)
  have hf : eCS q N p = Function.update p (firstMin (unitsS q p) N - 1) (flipDown q (p (firstMin (unitsS q p) N - 1))) := rfl
  unfold fCS
  rw [h1, lastMin_eW hu hE]
  rw [hf, Function.update_self, Function.update_idem, flipUp_flipDown q h2.1 h2.2, Function.update_eq_self]

/-! ### counting under single-position updates -/

lemma cnt_update (x N w : ℕ) (hw : w < N) (p : ℕ → Finset ℕ) (s : Finset ℕ) :
    cnt x N (Function.update p w s) = cnt x N p + ((if x ∈ s then 1 else 0) - (if x ∈ p w then 1 else 0)) := by
  unfold cnt
  have hmem : w ∈ range N := mem_range.mpr hw
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun v => if x ∈ p v then (1:ℤ) else 0) hmem]
  rw [Function.update_self]
  have : ∑ v ∈ (range N).erase w, (if x ∈ Function.update p w s v then (1:ℤ) else 0)
      = ∑ v ∈ (range N).erase w, (if x ∈ p v then (1:ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [this]; ring

lemma cnt_flipUp (q : ℕ) {σ : Finset ℕ} (h1 : q ∈ σ) (h2 : q + 1 ∉ σ) (x : ℕ) :
    ((if x ∈ flipUp q σ then (1:ℤ) else 0) - (if x ∈ σ then 1 else 0))
      = (if x = q + 1 then 1 else 0) - (if x = q then 1 else 0) := by
  unfold flipUp
  by_cases hx : x = q + 1
  · subst hx; simp [h2]
  · by_cases hx' : x = q
    · subst hx'; simp [h1]
    · simp [hx, hx']

lemma cnt_flipDown (q : ℕ) {σ : Finset ℕ} (h1 : q ∉ σ) (h2 : q + 1 ∈ σ) (x : ℕ) :
    ((if x ∈ flipDown q σ then (1:ℤ) else 0) - (if x ∈ σ then 1 else 0))
      = (if x = q then 1 else 0) - (if x = q + 1 then 1 else 0) := by
  unfold flipDown
  by_cases hx : x = q + 1
  · subst hx; simp [h2]
  · by_cases hx' : x = q
    · subst hx'; simp [h1]
    · simp [hx, hx']

/-! ### weight shifts, short node -/

theorem wtC_fCS {m j : ℕ} (i : Fin m) (hi : i.val + 1 < m) (p : ℕ → Finset ℕ)
    (hF : CanF (unitsS (m - i.val - 1) p) (2 * j)) :
    wtC m j (fCS (m - i.val - 1) (2 * j) p) = wtC m j p - alphaC i := by
  have hu := unitW_unitsS (m - i.val - 1) p (2 * j)
  have hl := canF_lastMin_lt hu hF
  have h2 := stepS_eq_one.mp (canF_step hu hF)
  funext k
  unfold wtC fCS
  rw [cnt_update _ _ _ hl, cnt_flipUp _ h2.1 h2.2]
  simp only [Pi.sub_apply, alphaC]
  have hk := k.isLt
  simp only [Fin.ext_iff]
  split_ifs <;> omega

/-! ### chain-level inverses, long node -/

theorem eCL_fCL (j : ℕ) (p : ℕ → Finset ℕ) (hF : CanF (unitsL p) j) : eCL j (fCL j p) = p := by
  have hu := unitW_unitsL p j
  have h1 := unitsL_fCL j p hF
  have h2 := aL_eq_one.mp (canF_step hu hF)
  unfold eCL
  rw [h1, firstMin_fW hu hF]
  simp only [Nat.add_sub_cancel]
  funext v
  unfold fCL
  by_cases ha : v = 2 * lastMin (unitsL p) j + 1
  · subst ha
    simp [Function.update_of_ne, h2.2]
  · by_cases hb : v = 2 * lastMin (unitsL p) j
    · subst hb
      simp [Function.update_of_ne, h2.1]
    · simp [Function.update_of_ne, ha, hb]

theorem fCL_eCL (j : ℕ) (p : ℕ → Finset ℕ) (hE : CanE (unitsL p) j) : fCL j (eCL j p) = p := by
  have hu := unitW_unitsL p j
  have h1 := unitsL_eCL j p hE
  have h2 := aL_eq_neg_one.mp (canE_step hu hE)
  unfold fCL
  rw [h1, lastMin_eW hu hE]
  funext v
  unfold eCL
  by_cases ha : v = 2 * (firstMin (unitsL p) j - 1) + 1
  · subst ha
    simp [Function.update_of_ne, h2.2]
  · by_cases hb : v = 2 * (firstMin (unitsL p) j - 1)
    · subst hb
      simp [Function.update_of_ne, h2.1]
    · simp [Function.update_of_ne, ha, hb]

/-! ### weight shift, long node -/

theorem wtC_fCL {m j : ℕ} (i : Fin m) (hi : i.val + 1 = m) (p : ℕ → Finset ℕ)
    (hF : CanF (unitsL p) j) : wtC m j (fCL j p) = wtC m j p - alphaC i := by
  have hl := canF_lastMin_lt (unitW_unitsL p j) hF
  have h2 := aL_eq_one.mp (canF_step (unitW_unitsL p j) hF)
  funext k
  unfold wtC fCL
  rw [cnt_update _ _ _ (show 2 * lastMin (unitsL p) j + 1 < 2 * j by omega),
    Function.update_of_ne (show 2 * lastMin (unitsL p) j + 1 ≠ 2 * lastMin (unitsL p) j by omega),
    cnt_update _ _ _ (show 2 * lastMin (unitsL p) j < 2 * j by omega)]
  simp only [Pi.sub_apply, alphaC, Finset.mem_insert]
  have hk := k.isLt
  by_cases hx : m - k.val = 1
  · simp only [hx, h2.1, h2.2, true_or, if_true, if_false, Fin.ext_iff]
    split_ifs <;> omega
  · simp only [hx, false_or, if_false, Fin.ext_iff]
    split_ifs <;> omega

/-! ### endpoint identities: coroot pairing of the weight = height -/

lemma cnt_diff (q N : ℕ) (p : ℕ → Finset ℕ) : cnt q N p - cnt (q + 1) N p = uh (unitsS q p) N := by
  unfold cnt uh unitsS stepS
  rw [← Finset.sum_sub_distrib]

theorem cC_wtC_short {m j : ℕ} (i : Fin m) (hi : i.val + 1 < m) (p : ℕ → Finset ℕ) :
    cC i (wtC m j p) = uh (unitsS (m - i.val - 1) p) (2 * j) := by
  rw [cC_apply_short i hi, ← cnt_diff]
  unfold wtC
  have e1 : m - i.val = m - i.val - 1 + 1 := by omega
  have e2 : m - (⟨i.val + 1, hi⟩ : Fin m).val = m - i.val - 1 := by simp; omega
  rw [e2]; nth_rewrite 1 [e1]; ring

lemma cnt_one_even (p : ℕ → Finset ℕ) (j : ℕ) :
    (j : ℤ) - cnt 1 (2 * j) p = uh (unitsL p) j := by
  induction j with
  | zero => simp [cnt, uh]
  | succ n ih =>
    rw [uh_succ, ← ih]
    have : cnt 1 (2 * (n + 1)) p = cnt 1 (2 * n) p + (if 1 ∈ p (2 * n) then 1 else 0) + (if 1 ∈ p (2 * n + 1) then 1 else 0) := by
      unfold cnt
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    rw [this]
    unfold unitsL aL
    push_cast
    split_ifs <;> ring

theorem cC_wtC_long {m j : ℕ} (i : Fin m) (hi : i.val + 1 = m) (p : ℕ → Finset ℕ) :
    cC i (wtC m j p) = uh (unitsL p) j := by
  rw [cC_apply_last i (by omega)]
  unfold wtC
  have : m - i.val = 1 := by omega
  rw [this]; exact cnt_one_even p j

end DM3LG
#print axioms DM3LG.eCL_fCL
#print axioms DM3LG.fCL_eCL
#print axioms DM3LG.eCS_fCS
#print axioms DM3LG.fCS_eCS
#print axioms DM3LG.wtC_fCS
#print axioms DM3LG.wtC_fCL
#print axioms DM3LG.cC_wtC_short
#print axioms DM3LG.cC_wtC_long
