import Mathlib
import LGWeightId
import LGChainLong3

/-!
# LGBridge1 — shifted diagrams versus shapes (sets of parts)

`prS S = {t+1 : t ∈ S}`.  `diag S ⊆ diag T ↔ Cont (prS S) (prS T)`.
-/
namespace DM3LG
open Finset

variable {m : ℕ}

def prS (S : Finset (Fin m)) : Finset ℕ := S.image (fun t : Fin m => t.val + 1)

lemma mem_prS {S : Finset (Fin m)} {x : ℕ} : x ∈ prS S ↔ ∃ t ∈ S, t.val + 1 = x := by
  unfold prS; simp

lemma card_prS (S : Finset (Fin m)) : (prS S).card = S.card := by
  unfold prS
  exact Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))

lemma prS_pos {S : Finset (Fin m)} : ∀ x ∈ prS S, 1 ≤ x := by
  intro x hx; obtain ⟨t, _, rfl⟩ := mem_prS.mp hx; omega

lemma prS_le {S : Finset (Fin m)} : ∀ x ∈ prS S, x ≤ m := by
  intro x hx; obtain ⟨t, _, rfl⟩ := mem_prS.mp hx; have := t.isLt; omega

lemma cntGe_prS (S : Finset (Fin m)) (t : ℕ) :
    cntGe (prS S) t = ((Finset.range m).filter (fun a => 0 < rowLen S a ∧ t ≤ rowLen S a)).card := by
  have h1 : (prS S).filter (fun x => t ≤ x) = (S.filter (fun x : Fin m => t ≤ x.val + 1)).image (fun x : Fin m => x.val + 1) := by
    ext x; simp only [prS, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩; exact ⟨y, ⟨hy, h⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, h⟩
  unfold cntGe
  rw [h1, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))]
  apply Finset.card_bij (fun x _ => rowIdx S x)
  · intro x hx
    rw [Finset.mem_filter] at hx
    have h2 := rowLen_at S hx.1
    have h3 := rowIdx_lt_card S hx.1
    have h4 := card_le_m S
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, by omega⟩
  · intro x hx y hy h
    exact rowIdx_inj S (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    have hbS := (rowLen_pos_iff S b).mp hb.2.1
    obtain ⟨x, hx, rfl⟩ := exists_rowIdx S hbS
    refine ⟨x, ?_, rfl⟩
    have := rowLen_at S hx
    exact Finset.mem_filter.mpr ⟨hx, by omega⟩

theorem cont_prS_iff {S T : Finset (Fin m)} : Cont (prS S) (prS T) ↔ diag S ⊆ diag T := by
  constructor
  · intro hc
    apply rows_mono
    intro a
    by_contra hlt
    push Not at hlt
    -- rowLen T a < rowLen S a, so a < |S|
    have hpos : 0 < rowLen S a := by omega
    set t := rowLen S a with ht
    have hc' := hc t
    rw [cntGe_prS, cntGe_prS] at hc'
    have hsub : (Finset.range (a + 1)) ⊆ (Finset.range m).filter (fun a' => 0 < rowLen S a' ∧ t ≤ rowLen S a') := by
      intro a' ha'
      have ha'a : a' ≤ a := by simpa [Nat.lt_succ_iff] using ha'
      have hSa : a < S.card := (rowLen_pos_iff S a).mp hpos
      have := card_le_m S
      simp only [Finset.mem_filter, Finset.mem_range]
      rcases Nat.lt_or_ge a' a with h | h
      · have := rowLen_strict S a' a h hpos
        exact ⟨by omega, by omega, by omega⟩
      · have : a' = a := by omega
        subst this; exact ⟨by omega, hpos, le_refl _⟩
    have hTsub : (Finset.range m).filter (fun a' => 0 < rowLen T a' ∧ t ≤ rowLen T a') ⊆ Finset.range a := by
      intro a' ha'
      simp only [Finset.mem_filter, Finset.mem_range] at ha' ⊢
      by_contra hge
      push Not at hge
      rcases Nat.lt_or_ge a a' with h | h
      · have := rowLen_strict T a a' h ha'.2.1
        omega
      · have : a' = a := by omega
        subst this; omega
    have := Finset.card_le_card hsub
    have := Finset.card_le_card hTsub
    simp only [Finset.card_range] at *
    omega
  · intro h t
    rw [cntGe_prS, cntGe_prS]
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    have := rowLen_mono_of_diag h a
    exact ⟨ha.1, by omega, by omega⟩

end DM3LG
#print axioms DM3LG.cont_prS_iff
