import Mathlib
import LGBridge3

namespace DM3LG
open Finset

lemma count_antitone {N : ℕ} (A : ℕ → Prop) [DecidablePred A]
    (hA : ∀ v v', v ≤ v' → v' < N → A v' → A v) :
    ∀ v, v < N → (v + 1 ≤ ((range N).filter A).card ↔ A v) := by
  intro v hv
  constructor
  · intro h
    by_contra hn
    have hsub : (range N).filter A ⊆ range v := by
      intro v'' hv''
      simp only [mem_filter, mem_range] at hv'' ⊢
      by_contra hge; push Not at hge
      exact hn (hA v v'' hge hv''.1 hv''.2)
    have := Finset.card_le_card hsub
    simp at this; omega
  · intro h
    have hsub : range (v + 1) ⊆ (range N).filter A := by
      intro v'' hv''
      simp only [mem_filter, mem_range] at hv'' ⊢
      exact ⟨by omega, hA v'' v (by omega) hv h⟩
    have := Finset.card_le_card hsub
    simpa using this

lemma even_count {j : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ u, 2 * u + 1 < 2 * j → (P (2 * u) ↔ P (2 * u + 1))) :
    Even ((range (2 * j)).filter P).card := by
  rw [Finset.card_filter]
  suffices h : ∀ n, n ≤ j → Even (∑ v ∈ range (2 * n), if P v then 1 else 0) from h j le_rfl
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 := ih (by omega)
    have h2 := hP n (by omega)
    have h3 : (if P (2 * n) then 1 else 0) + (if P (2 * n + 1) then 1 else 0) = 2 * (if P (2 * n) then 1 else 0) := by
      by_cases h : P (2 * n)
      · have := h2.mp h; simp [h, this]
      · have : ¬ P (2 * n + 1) := fun h' => h (h2.mpr h'); simp [h, this]
    rw [add_assoc, h3]
    exact h1.add (even_two_mul _)

end DM3LG
