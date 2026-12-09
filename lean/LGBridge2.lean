import Mathlib
import LGBridge1

/-!
# LGBridge2 — from an admissible map to an admissible chain (levels `L_v = {G ≤ 2j - v}`)
-/
namespace DM3LG
open Finset

variable {m : ℕ} {j : ℕ} {S0 : Finset (Fin m)}

lemma mem_Sτ (τ : LowerSet (P0 S0)) (y : P0 S0) : y ∈ τ ↔ y.1 ∈ diag (Sτ S0 τ) := by
  have h := (Sτ_spec τ).2
  conv_lhs => rw [h]
  exact mem_lsOf

lemma diag_Sτ_sub (τ : LowerSet (P0 S0)) : diag (Sτ S0 τ) ⊆ diag S0 := (Sτ_spec τ).1

lemma Sτ_mono {τ τ' : LowerSet (P0 S0)} (h : τ' ≤ τ) : diag (Sτ S0 τ') ⊆ diag (Sτ S0 τ) := by
  intro x hx
  have hx0 : x ∈ diag S0 := diag_Sτ_sub τ' hx
  have h1 : (⟨x, hx0⟩ : P0 S0) ∈ τ' := (mem_Sτ τ' ⟨x, hx0⟩).mpr hx
  exact (mem_Sτ τ ⟨x, hx0⟩).mp (h h1)

/-- the chain of an admissible map -/
noncomputable def chainOf (G : MonoParityMap j (Dg S0)) : ℕ → Finset ℕ :=
  fun v => if v < 2 * j then prS (Sτ S0 (lvlIdeal G (v + 1))) else ∅

lemma lvl_anti (G : MonoParityMap j (Dg S0)) {v v' : ℕ} (h : v ≤ v') : lvlIdeal G v' ≤ lvlIdeal G v := by
  intro x hx
  show G.1 x ≤ 2 * j - v
  have : G.1 x ≤ 2 * j - v' := hx
  omega

lemma adm_chainOf (G : MonoParityMap j (Dg S0)) : Adm (prS S0) (2 * j) (chainOf G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv x hx
    unfold chainOf at hx; rw [if_pos hv] at hx; exact prS_pos x hx
  · intro hN
    unfold chainOf; rw [if_pos hN]
    exact cont_prS_iff.mpr (diag_Sτ_sub _)
  · intro v hv
    unfold chainOf; rw [if_pos hv, if_pos (by omega)]
    exact cont_prS_iff.mpr (Sτ_mono (lvl_anti G (by omega)))
  · intro u hu
    unfold chainOf; rw [if_pos (by omega), if_pos hu, card_prS, card_prS]
    set A := Sτ S0 (lvlIdeal G (2 * u + 1)) with hA
    set B := Sτ S0 (lvlIdeal G (2 * u + 1 + 1)) with hB
    have hBA : diag B ⊆ diag A := Sτ_mono (lvl_anti G (by omega))
    have key : ∀ a, a < A.card → a < B.card := by
      intro a ha
      have h1 : (a, a) ∈ diag A := by
        have := (rowLen_pos_iff A a).mpr ha
        exact ⟨le_refl _, by change a < a + rowLen A a; omega⟩
      have h0 : (a, a) ∈ diag S0 := diag_Sτ_sub _ h1
      have h2 : (⟨(a, a), h0⟩ : P0 S0) ∈ lvlIdeal G (2 * u + 1) := (mem_Sτ _ _).mpr h1
      have h3 : G.1 ⟨(a, a), h0⟩ ≤ 2 * j - (2 * u + 1) := h2
      have hev := G.2.2.2 ⟨(a, a), h0⟩ rfl
      obtain ⟨r, hr⟩ := hev
      have h4 : (⟨(a, a), h0⟩ : P0 S0) ∈ lvlIdeal G (2 * u + 1 + 1) := by
        show G.1 ⟨(a, a), h0⟩ ≤ 2 * j - (2 * u + 1 + 1); omega
      have h5 := (mem_Sτ _ _).mp h4
      exact (rowLen_pos_iff B a).mp (by
        have := h5.2; change a < a + rowLen B a at this; omega)
    have key2 : ∀ a, a < B.card → a < A.card := by
      intro a ha
      have h1 : (a, a) ∈ diag B := by
        have := (rowLen_pos_iff B a).mpr ha
        exact ⟨le_refl _, by change a < a + rowLen B a; omega⟩
      have h5 := hBA h1
      exact (rowLen_pos_iff A a).mp (by
        have := h5.2; change a < a + rowLen A a at this; omega)
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      have := key B.card hlt; omega
    · by_contra hlt; push Not at hlt
      have := key2 A.card hlt; omega

lemma chainOf_mem (G : MonoParityMap j (Dg S0)) : chainOf G ∈ chainX (prS S0) (2 * j) := by
  rw [mem_chainX]
  refine ⟨adm_chainOf G, ?_⟩
  intro v hv; unfold chainOf; rw [if_neg (by omega)]

end DM3LG
#print axioms DM3LG.adm_chainOf
