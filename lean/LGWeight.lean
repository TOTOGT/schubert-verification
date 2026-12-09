import Mathlib
import LGCharacter
import LGLSEquiv
import LGTele

/-!
# LGWeight — the explicit level-set weight on admissible maps (formalising `weighted_char_vs_maps.py`)

For `G : MonoParityMap j (Dg S0)` and `1 ≤ v ≤ 2j` the level ideal is `{x | G x ≤ 2j - v}`; its
shifted diagram is `Sτ S0 (lvlIdeal G v)`.  The weight is
`wtMap G i = j - #{v ∈ [1,2j] | rev i ∈ Sτ (lvlIdeal G v)}`  (an integer by construction).
Here: (1) equality with the LS-path form (gap-weighted sum over cuts), for natural-number levels.
-/
namespace DM3LG
open RankOne

variable {m : ℕ} {j : ℕ} {S0 : Finset (Fin m)}

section generic
variable {P : Type*} [PartialOrder P] {D : Set P}

theorem depth_ge_iff_mem (S : LSPath j D) {v : ℕ} (hv : 1 ≤ v) {p : ℕ × LowerSet P}
    (hp : p ∈ S.cuts) (hvp : v ≤ p.1) (hmin : ∀ q ∈ S.cuts, v ≤ q.1 → p.1 ≤ q.1) (x : P) :
    v ≤ S.depth x ↔ x ∈ p.2 := by
  constructor
  · intro h
    rcases S.depth_cases x with h0 | ⟨q, hq, hxq, hd⟩
    · omega
    · have := hmin q hq (by omega)
      exact (S.mem_iff_le_depth hp x).mpr (by omega)
  · intro hx
    exact le_trans hvp (S.le_depth hp hx)

end generic

/-- level ideal of an order-preserving map -/
def lvlIdeal (G : MonoParityMap j (Dg S0)) (v : ℕ) : LowerSet (P0 S0) :=
  ⟨{x | G.1 x ≤ 2 * j - v}, fun _ _ hba ha => le_trans (G.2.1 hba) ha⟩

open Classical in
/-- **the explicit weight** (zero-based coordinate `i`; part `m-i` ↔ element `rev i`). -/
noncomputable def wtMap (G : MonoParityMap j (Dg S0)) (i : Fin m) : ℤ :=
  (j : ℤ) - (((Finset.Icc 1 (2 * j)).filter
    (fun v => Fin.rev i ∈ Sτ S0 (lvlIdeal G v))).card : ℤ)

open Classical in
/-- the same weight read off the cuts of an LS-parity path (gap-weighted). -/
noncomputable def wtLS (L : LSPath j (Dg S0)) (i : Fin m) : ℤ :=
  (j : ℤ) - ∑ p ∈ L.cuts, (((p.1 - prevLvl L.cuts p.1 : ℕ) : ℤ) *
    (if Fin.rev i ∈ Sτ S0 p.2 then 1 else 0))

open Classical in
theorem wtMap_eq_wtLS (hj : 1 ≤ j) (L : LSPath j (Dg S0)) (i : Fin m) :
    wtMap (pathEquivMono hj L) i = wtLS L i := by
  unfold wtMap wtLS
  congr 1
  have hG : ∀ x, (pathEquivMono hj L).1 x = 2 * j - L.depth x := fun x => rfl
  have key := tele_sum L.cuts (2 * j) L.inj L.range_ok L.terminal
    (fun X => if Fin.rev i ∈ Sτ S0 X then 1 else 0)
    (fun v => if Fin.rev i ∈ Sτ S0 (lvlIdeal (pathEquivMono hj L) v) then 1 else 0)
    (by
      intro v hv p hp hvp hmin
      have hv1 := (Finset.mem_Icc.mp hv).1
      have hv2 := (Finset.mem_Icc.mp hv).2
      have : lvlIdeal (pathEquivMono hj L) v = p.2 := by
        apply LowerSet.ext
        ext x
        have h1 := depth_ge_iff_mem L hv1 hp hvp hmin x
        have h2 := L.depth_le x
        show (pathEquivMono hj L).1 x ≤ 2 * j - v ↔ x ∈ p.2
        rw [hG x, ← h1]; omega
      simp only [this])
  have hcard : (((Finset.Icc 1 (2 * j)).filter
      (fun v => Fin.rev i ∈ Sτ S0 (lvlIdeal (pathEquivMono hj L) v))).card : ℤ)
      = ((∑ v ∈ Finset.Icc 1 (2 * j),
        (if Fin.rev i ∈ Sτ S0 (lvlIdeal (pathEquivMono hj L) v) then 1 else 0) : ℕ) : ℤ) := by
    rw [Finset.sum_boole]; simp
  rw [hcard, key]
  push_cast
  simp

end DM3LG

open DM3LG in
#print axioms wtMap_eq_wtLS
