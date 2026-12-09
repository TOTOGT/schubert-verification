import Mathlib
import LGBridge6

namespace DM3LG
open Finset

variable {m : ℕ}

lemma signOfSet_signVec (S : Finset (Fin m)) : SignVec (signOfSet S) := signVec_signOfSet S

theorem shape_short {S0 S0' : Finset (Fin m)} (i : Fin m) (hi : i.val + 1 < m)
    (hrel : (simpleRO i).sL (signOfSet S0') = signOfSet S0) (hc : cC i (signOfSet S0) < 0) :
    (m - i.val - 1) + 1 ∈ prS S0 ∧ (m - i.val - 1) ∉ prS S0 ∧
      prS S0' = flipDown (m - i.val - 1) (prS S0) := by
  have hs := signOfSet_signVec S0
  have hinv : (simpleRO i).sL (signOfSet S0) = signOfSet S0' := by rw [← hrel]; exact (simpleRO i).sL_sL _
  have hc' := hc
  rw [cC_apply_short i hi] at hc'
  have hi1 : (signOfSet S0) i = -1 ∧ (signOfSet S0) ⟨i.val + 1, hi⟩ = 1 := by
    rcases hs i with h1 | h1 <;> rcases hs ⟨i.val + 1, hi⟩ with h2 | h2 <;> simp_all
  have hq1 : (m - i.val - 1) + 1 = m - i.val := by omega
  have hq0 : m - i.val - 1 = m - (⟨i.val + 1, hi⟩ : Fin m).val := by simp; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hq1, mem_prS_sign]; exact hi1.1
  · rw [hq0, mem_prS_sign]; rw [hi1.2]; simp
  · apply prS_ext_of_coords
    · intro x hx; unfold flipDown at hx
      simp only [Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | hx
      · omega
      · exact prS_pos x hx.2
    · intro x hx; unfold flipDown at hx
      simp only [Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | hx
      · omega
      · exact prS_le x hx.2
    · intro k
      have hf := sL_short_formula i hi (signOfSet S0) k
      rw [hinv] at hf
      show (signOfSet S0') k = -1 ↔ _
      rw [hf]
      unfold flipDown
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hk : k = i
      · subst hk
        simp only [if_true]
        rw [hi1.2]
        have h3 : ¬ (m - k.val = m - k.val - 1) := by omega
        constructor
        · intro h; norm_num at h
        · rintro (h | ⟨h, _⟩)
          · exact absurd h h3
          · exact absurd (by omega : m - k.val = m - k.val - 1 + 1) h
      · by_cases hk2 : k.val = i.val + 1
        · have : k = ⟨i.val + 1, hi⟩ := Fin.ext hk2
          simp only [hk, hk2, if_false, if_true]
          rw [hi1.1]
          refine (iff_true_left rfl).mpr ?_
          left; omega
        · simp only [hk, hk2, if_false]
          rw [← mem_prS_sign]
          have h1 : ¬ (m - k.val = m - i.val - 1) := by
            intro h; apply hk2; have := k.isLt; omega
          have h2 : m - k.val ≠ m - i.val - 1 + 1 := by
            intro h; apply hk; apply Fin.ext; have := k.isLt; omega
          simp [h1, h2]

theorem shape_long {S0 S0' : Finset (Fin m)} (i : Fin m) (hi : i.val + 1 = m)
    (hrel : (simpleRO i).sL (signOfSet S0') = signOfSet S0) (hc : cC i (signOfSet S0) < 0) :
    1 ∈ prS S0 ∧ prS S0' = (prS S0).erase 1 := by
  have hs := signOfSet_signVec S0
  have hinv : (simpleRO i).sL (signOfSet S0) = signOfSet S0' := by rw [← hrel]; exact (simpleRO i).sL_sL _
  have hnl : ¬ i.val + 1 < m := by omega
  have hc' := hc
  rw [cC_apply_last i hnl] at hc'
  have hi1 : (signOfSet S0) i = -1 := by rcases hs i with h1 | h1 <;> simp_all
  have hm1 : m - i.val = 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [← hm1, mem_prS_sign]; exact hi1
  · apply prS_ext_of_coords
    · intro x hx; exact prS_pos x (Finset.mem_of_mem_erase hx)
    · intro x hx; exact prS_le x (Finset.mem_of_mem_erase hx)
    · intro k
      have hf := sL_last_formula i hnl (signOfSet S0) k
      rw [hinv] at hf
      show (signOfSet S0') k = -1 ↔ _
      rw [hf, Finset.mem_erase]
      by_cases hk : k = i
      · subst hk
        simp only [if_true]
        rw [hi1]
        have : m - k.val = 1 := hm1
        simp [this]
      · simp only [hk, if_false]
        rw [← mem_prS_sign]
        have h2 : m - k.val ≠ 1 := by
          intro h; apply hk; apply Fin.ext; have := k.isLt; omega
        simp [h2]

end DM3LG
#print axioms DM3LG.shape_short
#print axioms DM3LG.shape_long
