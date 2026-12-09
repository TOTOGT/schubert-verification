import Mathlib
import LGEndpoint
import LGCanonical

/-!
# LGWeightId — the concrete weighted-character statement (replacing the arbitrary weight function)

`wtVec G : Lat m` is the explicit level-set weight (`wtMap`); `wgfMaps j S0 = Σ_G e^{wtVec G}` over
the admissible maps `MonoParityMap j (Dg S0)`.  `WeightedIdConcrete` (Prop, NOT proved) says
`D_L e^{jω} = wgfMaps j S0` for every canonical descent word `L` of `S0`.
Proved here: finiteness; `aug (wgfMaps) = #maps`; the sum can be indexed by the manuscript's
`IndPath`s with the rational LS endpoint weight, which is integral; and
`WeightedIdConcrete → AlgCharW` (so the weighted identity strictly strengthens the count identity).
-/
namespace DM3LG
open RankOne

variable {m : ℕ} {j : ℕ} {S0 : Finset (Fin m)}

theorem diag_finite (S : Finset (Fin m)) : (diag S).Finite := by
  apply (Set.Finite.prod (Set.finite_Iio m) (Set.finite_Iio (2 * m))).subset
  intro x hx
  obtain ⟨hab, hb⟩ := hx
  have hpos : 0 < rowLen S x.1 := by omega
  have h1 : x.1 < S.card := (rowLen_pos_iff S x.1).mp hpos
  have h2 := rowLen_le S x.1
  have h3 : S.card ≤ m := by simpa using Finset.card_le_univ S
  exact ⟨by simp only [Set.mem_Iio]; omega, by simp only [Set.mem_Iio]; omega⟩

instance (S0 : Finset (Fin m)) : Finite (P0 S0) := (diag_finite S0).to_subtype

instance finiteMono (j : ℕ) (S0 : Finset (Fin m)) : Finite (MonoParityMap j (Dg S0)) := by
  refine Finite.of_injective
    (fun G : MonoParityMap j (Dg S0) => fun x : P0 S0 => (⟨G.1 x, Nat.lt_succ_of_le (G.2.2.1 x)⟩ : Fin (2 * j + 1)))
    ?_
  intro G H h
  apply Subtype.ext; funext x
  have := congrFun h x
  simpa using congrArg Fin.val this

/-- the explicit weight as a lattice vector -/
noncomputable def wtVec (G : MonoParityMap j (Dg S0)) : Lat m := fun i => wtMap G i

noncomputable def wgfMaps (j : ℕ) (S0 : Finset (Fin m)) : Lau m :=
  letI := Fintype.ofFinite (MonoParityMap j (Dg S0)); wgf (fun G : MonoParityMap j (Dg S0) => wtVec G)

theorem aug_wgfMaps (j : ℕ) (S0 : Finset (Fin m)) :
    aug (wgfMaps j S0) = Nat.card (MonoParityMap j (Dg S0)) := by
  unfold wgfMaps
  letI := Fintype.ofFinite (MonoParityMap j (Dg S0))
  rw [aug_wgf, Nat.card_eq_fintype_card]

/-- indexed by the manuscript's LS paths -/
theorem wgfMaps_eq_sum_indPath (hj : 1 ≤ j) (S0 : Finset (Fin m)) [Fintype (IndPath j S0)] :
    wgfMaps j S0 = ∑ I : IndPath j S0, eM (wtVec (indEquivMono hj I)) := by
  unfold wgfMaps wgf
  letI := Fintype.ofFinite (MonoParityMap j (Dg S0))
  exact (Fintype.sum_equiv (indEquivMono hj) _ (fun G => eM (wtVec G)) (fun _ => rfl)).symm

/-- the rational LS endpoint weight is integral and equals the explicit weight -/
theorem endpt_integral (hj : 1 ≤ j) (I : IndPath j S0) (i : Fin m) :
    ∃ z : ℤ, endpt I i = z ∧ z = wtVec (indEquivMono hj I) i :=
  ⟨wtVec (indEquivMono hj I) i, (wtMap_eq_endpt hj I i).symm, rfl⟩

/-- **Concrete weighted-character statement** (hypothesis form; NOT proved). -/
def WeightedIdConcrete : Prop :=
  ∀ (S0 : Finset (Fin m)) (j : ℕ), 1 ≤ j → ∀ L, IsDescentWord S0 L →
    Dword L (eM ((j : ℤ) • omegaC)) = wgfMaps j S0

theorem algCharW_of_weighted (h : WeightedIdConcrete (m := m)) : AlgCharW (m := m) := by
  intro S0 j hj L hL
  rw [h S0 j hj L hL, aug_wgfMaps, card_ind_eq hj]

end DM3LG

open DM3LG in
#print axioms algCharW_of_weighted
open DM3LG in
#print axioms wgfMaps_eq_sum_indPath
open DM3LG in
#print axioms endpt_integral
