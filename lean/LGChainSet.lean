import Mathlib
import LGChainWeight
import LGChainFamily3

namespace DM3LG
open Finset

def chainSet (κ : Finset ℕ) (N : ℕ) : Set (ℕ → Finset ℕ) := {p | Adm κ N p ∧ ∀ v, N ≤ v → p v = ∅}

lemma adm_cont_kappa {κ : Finset ℕ} {N : ℕ} {p : ℕ → Finset ℕ} (hA : Adm κ N p) :
    ∀ v, v < N → Cont (p v) κ := by
  intro v
  induction v with
  | zero => intro hv; exact hA.2.1 hv
  | succ v ih => intro hv; exact cont_trans (hA.2.2.1 v hv) (ih (by omega))

lemma cont_le_sup {l k : Finset ℕ} (h : Cont l k) {x : ℕ} (hx : x ∈ l) : x ≤ k.sup id := by
  have h1 := h x
  have h0 : 0 < cntGe l x := by
    unfold cntGe; exact Finset.card_pos.mpr ⟨x, by simp [hx]⟩
  have h2 : 0 < cntGe k x := by omega
  unfold cntGe at h2
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h2
  simp only [mem_filter] at hy
  exact le_trans hy.2 (Finset.le_sup (f := id) hy.1)

lemma chainSet_finite (κ : Finset ℕ) (N : ℕ) : (chainSet κ N).Finite := by
  classical
  apply Set.Finite.subset (Set.Finite.image
    (fun f : Fin N → Finset ℕ => fun v => if h : v < N then f ⟨v, h⟩ else ∅)
    (Set.Finite.pi (t := fun _ : Fin N => ((↑((range (κ.sup id + 1)).powerset) : Set (Finset ℕ))))
      (fun _ => Finset.finite_toSet _)))
  intro p hp
  refine ⟨fun i => p i, ?_, ?_⟩
  · rw [Set.mem_univ_pi]
    intro i
    simp only [Finset.mem_coe, Finset.mem_powerset]
    intro x hx
    have := cont_le_sup (adm_cont_kappa hp.1 i i.isLt) hx
    exact mem_range.mpr (by omega)
  · funext v
    by_cases h : v < N
    · simp [h]
    · simp only [h, dif_neg, not_false_eq_true]
      exact (hp.2 v (by omega)).symm

noncomputable def chainX (κ : Finset ℕ) (N : ℕ) : Finset (ℕ → Finset ℕ) := (chainSet_finite κ N).toFinset

lemma mem_chainX {κ : Finset ℕ} {N : ℕ} {p : ℕ → Finset ℕ} :
    p ∈ chainX κ N ↔ Adm κ N p ∧ ∀ v, N ≤ v → p v = ∅ := by
  unfold chainX; rw [Set.Finite.mem_toFinset]; rfl

end DM3LG
