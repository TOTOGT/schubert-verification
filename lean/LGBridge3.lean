import Mathlib
import LGBridge2

namespace DM3LG
open Finset

variable {m : ℕ} {j : ℕ} {S0 : Finset (Fin m)}

lemma prS_injective : Function.Injective (prS (m := m)) := by
  unfold prS
  exact Finset.image_injective (fun a b h => Fin.ext (by simpa using h))

lemma mem_prS_rev (S : Finset (Fin m)) (i : Fin m) : (m - i.val) ∈ prS S ↔ Fin.rev i ∈ S := by
  rw [mem_prS]
  constructor
  · rintro ⟨t, ht, h⟩
    have : t = Fin.rev i := Fin.ext (by have := i.isLt; simp [Fin.val_rev]; omega)
    exact this ▸ ht
  · intro h
    exact ⟨Fin.rev i, h, by have := i.isLt; simp [Fin.val_rev]; omega⟩

theorem wtC_chainOf (G : MonoParityMap j (Dg S0)) : wtC m j (chainOf G) = wtVec G := by
  classical
  funext i
  unfold wtC wtVec wtMap
  congr 1
  unfold cnt
  have h1 : ∀ v ∈ range (2 * j), (if (m - i.val) ∈ chainOf G v then (1 : ℤ) else 0)
      = if Fin.rev i ∈ Sτ S0 (lvlIdeal G (v + 1)) then 1 else 0 := by
    intro v hv
    unfold chainOf
    rw [if_pos (mem_range.mp hv)]
    simp only [mem_prS_rev]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.card_filter]
  push_cast
  have : ∑ v ∈ range (2 * j), (if Fin.rev i ∈ Sτ S0 (lvlIdeal G (v + 1)) then (1 : ℤ) else 0)
      = ∑ v ∈ Icc 1 (2 * j), (if Fin.rev i ∈ Sτ S0 (lvlIdeal G v) then (1 : ℤ) else 0) := by
    rw [Finset.range_eq_Ico, show Icc 1 (2 * j) = Ico (0 + 1) (2 * j + 1) from by ext x; simp only [mem_Icc, mem_Ico]; omega,
      ← Finset.sum_Ico_add' (fun v => if Fin.rev i ∈ Sτ S0 (lvlIdeal G v) then (1 : ℤ) else 0) 0 (2 * j) 1]
  rw [this]

theorem chainOf_injective : Function.Injective (chainOf (j := j) (S0 := S0)) := by
  intro G G' h
  have hL : ∀ v, v < 2 * j → lvlIdeal G (v + 1) = lvlIdeal G' (v + 1) := by
    intro v hv
    have := congrFun h v
    unfold chainOf at this
    rw [if_pos hv, if_pos hv] at this
    have e := prS_injective this
    rw [(Sτ_spec (lvlIdeal G (v + 1))).2, (Sτ_spec (lvlIdeal G' (v + 1))).2, e]
  apply Subtype.ext
  funext x
  have hx : ∀ v, 1 ≤ v → v ≤ 2 * j → (G.1 x ≤ 2 * j - v ↔ G'.1 x ≤ 2 * j - v) := by
    intro v h1 h2
    have := hL (v - 1) (by omega)
    rw [show v - 1 + 1 = v by omega] at this
    exact SetLike.ext_iff.mp this x
  have g1 := G.2.2.1 x
  have g2 := G'.2.2.1 x
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hx (2 * j - G.1 x) (by omega) (by omega)
    have h3 : G.1 x ≤ 2 * j - (2 * j - G.1 x) := by omega
    have := this.mp h3
    omega
  · have := hx (2 * j - G'.1 x) (by omega) (by omega)
    have h3 : G'.1 x ≤ 2 * j - (2 * j - G'.1 x) := by omega
    have := this.mpr h3
    omega

end DM3LG
#print axioms DM3LG.wtC_chainOf
#print axioms DM3LG.chainOf_injective
