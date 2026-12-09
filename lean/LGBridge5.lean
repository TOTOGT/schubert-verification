import Mathlib
import LGBridge4

namespace DM3LG
open Finset

variable {m : ℕ} {j : ℕ} {S0 : Finset (Fin m)}

theorem chainOf_surj (p : ℕ → Finset ℕ) (hp : p ∈ chainX (prS S0) (2 * j)) :
    ∃ G : MonoParityMap j (Dg S0), chainOf G = p := by
  classical
  obtain ⟨hA, hjunk⟩ := mem_chainX.mp hp
  let Sv : ℕ → Finset (Fin m) := fun v => Finset.univ.filter (fun t : Fin m => t.val + 1 ∈ p v)
  have hle : ∀ v, v < 2 * j → ∀ x ∈ p v, 1 ≤ x ∧ x ≤ m := by
    intro v hv x hx
    refine ⟨hA.1 v hv x hx, ?_⟩
    have h1 := cont_le_sup (adm_cont_kappa hA v hv) hx
    have h2 : (prS S0).sup id ≤ m := Finset.sup_le (fun y hy => prS_le y hy)
    omega
  have hpr : ∀ v, v < 2 * j → prS (Sv v) = p v := by
    intro v hv
    ext x
    rw [mem_prS]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa [Sv] using ht
    · intro hx
      obtain ⟨h1, h2⟩ := hle v hv x hx
      refine ⟨⟨x - 1, by omega⟩, ?_, by simp; omega⟩
      simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
      have : x - 1 + 1 = x := by omega
      rw [this]; exact hx
  have hdg : ∀ v, v < 2 * j → diag (Sv v) ⊆ diag S0 := fun v hv =>
    cont_prS_iff.mp (by rw [hpr v hv]; exact adm_cont_kappa hA v hv)
  have hnest : ∀ v v', v ≤ v' → v' < 2 * j → diag (Sv v') ⊆ diag (Sv v) := by
    intro v v' h
    induction v', h using Nat.le_induction with
    | base => intro _; exact fun _ h => h
    | succ v' hv ih =>
      intro hlt
      have step : diag (Sv (v' + 1)) ⊆ diag (Sv v') :=
        cont_prS_iff.mp (by rw [hpr (v' + 1) hlt, hpr v' (by omega)]; exact hA.2.2.1 v' hlt)
      exact step.trans (ih (by omega))
  let I : ℕ → LowerSet (P0 S0) := fun v => lsOf S0 (Sv v)
  have hmono : Monotone (fun x : P0 S0 => 2 * j - ((range (2 * j)).filter (fun v => x ∈ I v)).card) := by
    intro x y hxy
    apply Nat.sub_le_sub_left
    apply Finset.card_le_card
    intro v hv
    simp only [mem_filter] at hv ⊢
    exact ⟨hv.1, (I v).lower hxy hv.2⟩
  have hbd : ∀ x : P0 S0, 2 * j - ((range (2 * j)).filter (fun v => x ∈ I v)).card ≤ 2 * j :=
    fun x => Nat.sub_le _ _
  have hcard : ∀ x : P0 S0, ((range (2 * j)).filter (fun v => x ∈ I v)).card ≤ 2 * j := fun x => by
    have := Finset.card_filter_le (range (2 * j)) (fun v => x ∈ I v); simpa using this
  have hev : ∀ x ∈ Dg S0, Even (2 * j - ((range (2 * j)).filter (fun v => x ∈ I v)).card) := by
    intro x hx
    have hxa : x.1.1 = x.1.2 := hx
    have hmem : ∀ v, v < 2 * j → (x ∈ I v ↔ x.1.1 < (p v).card) := by
      intro v hv
      show x.1 ∈ diag (Sv v) ↔ _
      have hcp : (Sv v).card = (p v).card := by rw [← card_prS, hpr v hv]
      constructor
      · intro h
        have := h.2
        change x.1.2 < x.1.1 + rowLen (Sv v) x.1.1 at this
        have h3 : 0 < rowLen (Sv v) x.1.1 := by omega
        have := (rowLen_pos_iff (Sv v) x.1.1).mp h3
        rw [← hcp]; exact this
      · intro h
        have h4 : x.1.1 < (Sv v).card := by rw [hcp]; exact h
        have h3 := (rowLen_pos_iff (Sv v) x.1.1).mpr h4
        exact ⟨by omega, by change x.1.2 < x.1.1 + rowLen (Sv v) x.1.1; omega⟩
    have hfil : (range (2 * j)).filter (fun v => x ∈ I v) = (range (2 * j)).filter (fun v => x.1.1 < (p v).card) := by
      apply Finset.filter_congr
      intro v hv; exact hmem v (mem_range.mp hv)
    rw [hfil]
    have he := even_count (j := j) (fun v => x.1.1 < (p v).card) (by
      intro u hu
      rw [hA.2.2.2 u hu])
    obtain ⟨r, hr⟩ := he
    have hc := hcard x
    rw [hfil] at hc
    exact ⟨j - r, by omega⟩
  refine ⟨⟨fun x => 2 * j - ((range (2 * j)).filter (fun v => x ∈ I v)).card, hmono, hbd, hev⟩, ?_⟩
  funext v
  unfold chainOf
  by_cases hv : v < 2 * j
  · rw [if_pos hv]
    have hI : lvlIdeal (⟨fun x => 2 * j - ((range (2 * j)).filter (fun v => x ∈ I v)).card, hmono, hbd, hev⟩ :
        MonoParityMap j (Dg S0)) (v + 1) = I v := by
      apply LowerSet.ext
      ext x
      show 2 * j - ((range (2 * j)).filter (fun v => x ∈ I v)).card ≤ 2 * j - (v + 1) ↔ x ∈ I v
      have hanti : ∀ v1 v2, v1 ≤ v2 → v2 < 2 * j → x ∈ I v2 → x ∈ I v1 := by
        intro v1 v2 h12 h2 hx
        exact hnest v1 v2 h12 h2 hx
      have := count_antitone (N := 2 * j) (fun v => x ∈ I v) hanti v hv
      have hc := hcard x
      rw [← this]; omega
    rw [hI]
    have hS : Sτ S0 (I v) = Sv v :=
      lsOf_injective (diag_Sτ_sub _) (hdg v hv) ((Sτ_spec (I v)).2).symm
    rw [hS, hpr v hv]
  · rw [if_neg hv]; exact (hjunk v (by omega)).symm

end DM3LG
#print axioms DM3LG.chainOf_surj
