import Mathlib
import LGBridge5

namespace DM3LG
open Finset

variable {m : ℕ}

theorem wgfMaps_eq_chain (j : ℕ) (S0 : Finset (Fin m)) :
    wgfMaps j S0 = ∑ p ∈ chainX (prS S0) (2 * j), eM (wtC m j p) := by
  classical
  unfold wgfMaps wgf
  letI := Fintype.ofFinite (MonoParityMap j (Dg S0))
  refine Finset.sum_bij (fun G _ => chainOf G) (fun G _ => chainOf_mem G)
    (fun G _ G' _ h => chainOf_injective h) ?_ ?_
  · intro p hp
    obtain ⟨G, hG⟩ := chainOf_surj p hp
    exact ⟨G, Finset.mem_univ _, hG⟩
  · intro G _
    rw [wtC_chainOf]

/-! ### sign vectors and shapes -/

lemma mem_prS_sign (S : Finset (Fin m)) (k : Fin m) : (m - k.val) ∈ prS S ↔ signOfSet S k = -1 := by
  rw [mem_prS_rev]
  unfold signOfSet
  split_ifs with h <;> simp [h]

lemma mem_prS_coord (S : Finset (Fin m)) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ m) :
    x ∈ prS S ↔ signOfSet S ⟨m - x, by omega⟩ = -1 := by
  rw [← mem_prS_sign]
  have : m - (⟨m - x, by omega⟩ : Fin m).val = x := by simp; omega
  rw [this]

lemma prS_ext_of_coords {T : Finset (Fin m)} {K : Finset ℕ}
    (hK1 : ∀ x ∈ K, 1 ≤ x) (hKm : ∀ x ∈ K, x ≤ m)
    (h : ∀ k : Fin m, (signOfSet T k = -1 ↔ (m - k.val) ∈ K)) : prS T = K := by
  ext x
  by_cases hx : 1 ≤ x ∧ x ≤ m
  · rw [mem_prS_coord T hx.1 hx.2]
    have := h ⟨m - x, by omega⟩
    have e : m - (⟨m - x, by omega⟩ : Fin m).val = x := by simp; omega
    rw [e] at this; exact this
  · constructor
    · intro hx'; exact absurd ⟨prS_pos x hx', prS_le x hx'⟩ hx
    · intro hx'; exact absurd ⟨hK1 x hx', hKm x hx'⟩ hx

end DM3LG
