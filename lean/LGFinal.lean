import Mathlib
import LGBridge8

namespace DM3LG

theorem algCharW_proved {m : ℕ} : AlgCharW (m := m) := algCharW_of_weighted weightedIdConcrete

theorem theorem11a_geom_only {m : ℕ} (H : Finset (Fin m) → ℕ → ℕ) (hG : GeomIdW H)
    (S0 : Finset (Fin m)) {j : ℕ} (hj : 1 ≤ j) :
    H S0 j = Nat.card (MonoParityMap j (Dg S0)) :=
  theorem11a_canonical H algCharW_proved hG S0 hj

end DM3LG
#print axioms DM3LG.algCharW_proved
#print axioms DM3LG.theorem11a_geom_only
