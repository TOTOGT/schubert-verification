import Mathlib

/-!
# LGShapes — containment of strict partitions, the lifting step and the pair-parity lemma

A shape is a finite set of positive integers (the distinct parts of a strict partition = the row lengths
of a shifted diagram).  `Cont l k` is containment of shifted diagrams, expressed by counting parts `≥ t`.
Proved here (pure combinatorics, no crystals):
* `lifting` : if `q+1 ∈ k`, `q ∉ k`, `k' = k − {q+1} + {q}` is the shape of the corner-removed diagram, and
  `l ⊂ k` is a shape whose `α`-height step is nonnegative (`¬ (q+1 ∈ l ∧ q ∉ l)`), then `l ⊂ k'`.
* `parity_one` : if `l ⊂ k`, they have the same number of parts and `1 ∈ k`, then `1 ∈ l`
  (the "pairs have equal length" admissibility condition at the long node).
-/
namespace DM3LG
open Finset

/-- number of parts `≥ t` -/
def cntGe (l : Finset ℕ) (t : ℕ) : ℕ := (l.filter (fun x => t ≤ x)).card

/-- containment of shifted diagrams of strict partitions -/
def Cont (l k : Finset ℕ) : Prop := ∀ t, cntGe l t ≤ cntGe k t

lemma cntGe_succ (s : Finset ℕ) (t : ℕ) :
    cntGe s t = cntGe s (t + 1) + (if t ∈ s then 1 else 0) := by
  unfold cntGe
  by_cases ht : t ∈ s
  · have : s.filter (fun x => t ≤ x) = insert t (s.filter (fun x => t + 1 ≤ x)) := by
      ext x; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨hx, hle⟩
        by_cases h : x = t
        · exact Or.inl h
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (rfl | ⟨hx, hle⟩)
        · exact ⟨ht, le_rfl⟩
        · exact ⟨hx, by omega⟩
    rw [this, card_insert_of_notMem (by simp), if_pos ht]
  · have : s.filter (fun x => t ≤ x) = s.filter (fun x => t + 1 ≤ x) := by
      ext x; simp only [mem_filter]; constructor
      · rintro ⟨hx, hle⟩
        refine ⟨hx, ?_⟩
        rcases Nat.lt_or_ge t x with h | h
        · omega
        · have : x = t := by omega
          subst this; exact absurd hx ht
      · rintro ⟨hx, hle⟩; exact ⟨hx, by omega⟩
    rw [this, if_neg ht]; simp

/-- the counts of `k` and of `k' = k − {q+1} + {q}` -/
lemma cntGe_corner (k : Finset ℕ) (q : ℕ) (h1 : q + 1 ∈ k) (h0 : q ∉ k) (t : ℕ) :
    cntGe (insert q (k.erase (q + 1))) t + (if t = q + 1 then 1 else 0) = cntGe k t := by
  -- via the successor recursion on both sides
  have hq : q ∉ k.erase (q + 1) := fun h => h0 (mem_of_mem_erase h)
  have key : ∀ s, cntGe s t = (s.filter (fun x => t ≤ x)).card := fun s => rfl
  unfold cntGe
  rw [filter_insert]
  by_cases htq : t ≤ q
  · rw [if_pos htq, card_insert_of_notMem (by simp [hq]), filter_erase,
      card_erase_of_mem (by simp [h1]; omega), if_neg (by omega)]
    have : 0 < (k.filter (fun x => t ≤ x)).card :=
      card_pos.mpr ⟨q + 1, by simp [h1]; omega⟩
    omega
  · rw [if_neg htq, filter_erase]
    by_cases htq1 : t = q + 1
    · subst htq1
      rw [card_erase_of_mem (by simp [h1]), if_pos rfl]
      have : 0 < (k.filter (fun x => q + 1 ≤ x)).card :=
        card_pos.mpr ⟨q + 1, by simp [h1]⟩
      omega
    · rw [if_neg htq1, erase_eq_of_notMem (by simp; omega)]
      omega

/-- **Lifting step.** -/
theorem lifting (k l : Finset ℕ) (q : ℕ) (h1 : q + 1 ∈ k) (h0 : q ∉ k) (hc : Cont l k)
    (hd : ¬ (q + 1 ∈ l ∧ q ∉ l)) : Cont l (insert q (k.erase (q + 1))) := by
  intro t
  have hcorner := cntGe_corner k q h1 h0 t
  by_cases ht : t = q + 1
  · subst ht
    rw [if_pos rfl] at hcorner
    -- need cnt l (q+1) + 1 ≤ cnt k (q+1)
    by_cases hl : q + 1 ∈ l
    · have hql : q ∈ l := by
        by_contra h; exact hd ⟨hl, h⟩
      have c1 := hc q
      have e1 := cntGe_succ l q
      have e2 := cntGe_succ k q
      rw [if_pos hql] at e1; rw [if_neg h0] at e2
      omega
    · have c1 := hc (q + 1 + 1)
      have e1 := cntGe_succ l (q + 1)
      have e2 := cntGe_succ k (q + 1)
      rw [if_neg hl] at e1; rw [if_pos h1] at e2
      omega
  · rw [if_neg ht] at hcorner
    have := hc t
    omega

/-- **Pair parity.** -/
theorem parity_one (l k : Finset ℕ) (hl : ∀ x ∈ l, 1 ≤ x) (hk : ∀ x ∈ k, 1 ≤ x) (hc : Cont l k)
    (hcard : l.card = k.card) (h1 : 1 ∈ k) : 1 ∈ l := by
  by_contra hn
  have hl1 : cntGe l 1 = l.card := by
    unfold cntGe; congr 1; exact filter_true_of_mem (fun x hx => hl x hx)
  have hk1 : cntGe k 1 = k.card := by
    unfold cntGe; congr 1; exact filter_true_of_mem (fun x hx => hk x hx)
  have e1 := cntGe_succ l 1
  have e2 := cntGe_succ k 1
  rw [if_neg hn] at e1; rw [if_pos h1] at e2
  have := hc (1 + 1)
  omega

/-- the long-node and short-node nonnegativity of a top first step -/
theorem top_step_nonneg (a b h1 h2 : ℤ) (hh1 : h1 = a) (hh2 : h2 = a + b) (hm1 : -1 ≤ h1) (hm2 : -1 ≤ h2)
    (hpar : Even a ∨ a = b) : 0 ≤ a := by
  rcases hpar with ⟨c, hc⟩ | hab <;> omega

end DM3LG

#print axioms DM3LG.lifting
#print axioms DM3LG.parity_one
