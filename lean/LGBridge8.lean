import Mathlib
import LGBridge7

/-!
# LGBridge8 — `WeightedIdConcrete`

Induction over canonical descent words, using the admissible-chain Demazure recursions
(`char_short`, `char_long`), the bijection `MonoParityMap ≃ admissible chains` (weight preserving),
and the shape computation for one step of the descent.  No hypothesis beyond Mathlib.
-/
namespace DM3LG
open Finset

variable {m : ℕ}

lemma chainX_empty (j : ℕ) : chainX (∅ : Finset ℕ) (2 * j) = {fun _ => ∅} := by
  ext p
  rw [mem_chainX, Finset.mem_singleton]
  constructor
  · rintro ⟨hA, hj⟩
    funext v
    by_cases hv : v < 2 * j
    · apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have h1 := cont_le_sup (adm_cont_kappa hA v hv) hx
      have h2 := hA.1 v hv x hx
      simp at h1; omega
    · exact hj v (by omega)
  · rintro rfl
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
    · intro v _ x hx; simp at hx
    · intro _; intro t; simp [cntGe]
    · intro v _; intro t; simp [cntGe]
    · intro u _; rfl

theorem descent_chain (j : ℕ) (hj : 1 ≤ j) :
    ∀ (L : List (Fin m)) (S0 : Finset (Fin m)), IsDescentWord S0 L →
      Dword L (eM ((j : ℤ) • omegaC)) = ∑ p ∈ chainX (prS S0) (2 * j), eM (wtC m j p) := by
  intro L
  induction L with
  | nil =>
    intro S0 hd
    have h1 : signOfSet S0 = omegaC := by simpa [wordAct] using hd.1.symm
    have hS : S0 = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro t ht
      have := congrFun h1 (Fin.rev t)
      unfold signOfSet at this
      simp [ht, omegaC] at this
    subst hS
    have hp : prS (∅ : Finset (Fin m)) = ∅ := by simp [prS]
    rw [hp, chainX_empty, Finset.sum_singleton]
    simp only [Dword, LinearMap.id_apply]
    congr 1
    funext i
    simp [wtC, cnt, omegaC]
  | cons i L ih =>
    intro S0 hd
    obtain ⟨hw, hlen⟩ := hd
    obtain ⟨hs', hnu'⟩ := wordAct_bound L
    set μ' := wordAct L omegaC with hμ'
    have hrel0 : (simpleRO i).sL μ' = signOfSet S0 := by rw [← hw]; rfl
    have hsM : SignVec (signOfSet S0) := signVec_signOfSet S0
    have hinv : (simpleRO i).sL (signOfSet S0) = μ' := by rw [← hrel0]; exact (simpleRO i).sL_sL μ'
    have hnuM : nu (signOfSet S0) = (L.length : ℤ) + 1 := by rw [← hlen]; simp
    have hneg : cC i (signOfSet S0) < 0 := by
      rcases lt_trichotomy (cC i (signOfSet S0)) 0 with hc | hc | hc
      · exact hc
      · exfalso
        have h0 : (simpleRO i).sL (signOfSet S0) = signOfSet S0 := by
          rw [RankOne.sL_apply]
          have : (simpleRO i).c (signOfSet S0) = 0 := hc
          rw [this]; simp
        rw [h0] at hinv
        rw [hinv] at hnuM; omega
      · exfalso
        have hc' : cC i μ' < 0 := by
          have h2 : cC i μ' = - cC i (signOfSet S0) := by
            rw [← hinv]; exact (simpleRO i).c_sL _
          omega
        have := nu_sL hs' i hc'
        rw [hrel0] at this
        omega
    have hnuμ' : nu μ' = L.length := by
      have := nu_sL hsM i hneg
      rw [hinv] at this; omega
    -- the predecessor set
    classical
    let S0' : Finset (Fin m) := Finset.univ.filter (fun t => μ' (Fin.rev t) = -1)
    have hsign : signOfSet S0' = μ' := by
      funext k
      unfold signOfSet
      by_cases h : μ' k = -1
      · have : Fin.rev k ∈ S0' := by simp [S0', h]
        simp [this, h]
      · have : Fin.rev k ∉ S0' := by simp [S0', h]
        have h1 : μ' k = 1 := by rcases hs' k with h1 | h1; exact h1; exact absurd h1 h
        simp [this, h1]
    have hdesc : IsDescentWord S0' L := by
      refine ⟨by rw [hsign], ?_⟩
      rw [hsign, hnuμ']
    have hrel : (simpleRO i).sL (signOfSet S0') = signOfSet S0 := by rw [hsign]; exact hrel0
    have IH := ih S0' hdesc
    have hD : Dword (i :: L) (eM ((j : ℤ) • omegaC)) = (simpleRO i).D (Dword L (eM ((j : ℤ) • omegaC))) := rfl
    rw [hD, IH]
    by_cases hi : i.val + 1 < m
    · obtain ⟨h1, h0, hshape⟩ := shape_short i hi hrel hneg
      rw [hshape]
      exact (char_short hj i hi rfl h1 h0).symm
    · have hi' : i.val + 1 = m := by have := i.isLt; omega
      obtain ⟨h1, hshape⟩ := shape_long i hi' hrel hneg
      rw [hshape]
      exact (char_long hj i hi' h1).symm

/-- **`WeightedIdConcrete`** — the weighted character identity for canonical descent words. -/
theorem weightedIdConcrete : WeightedIdConcrete (m := m) := by
  intro S0 j hj L hL
  rw [wgfMaps_eq_chain, descent_chain j hj L S0 hL]

end DM3LG
#print axioms DM3LG.descent_chain
#print axioms DM3LG.weightedIdConcrete
