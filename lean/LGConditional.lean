import Mathlib
import LGLSEquiv

/-!
# LGConditional — Theorem 1.1(a) conditional on the classical inputs, in its exact logical shape

The classical inputs (G1) (Demazure character formula + vanishing for `H⁰(X_w, L_λ)`) and (LS)
(Littelmann's LS-path character formula) are NOT formalised.  Specialised to dimension counts they say
exactly: `H_κ(j) = #{LS paths of shape jω_m with initial direction ≤ κ}`.  This module takes that
count identity as an explicit hypothesis `hLS` (it is the whole classical content) and derives the
statement of Theorem 1.1(a) from it using only the theorems proved in this corpus.  Nothing here
proves `hLS`; it must not be read as a proof of the geometric statement.
-/
namespace DM3LG

variable {m : ℕ}

theorem theorem11a_of_classical_inputs
    (H : Finset (Fin m) → ℕ → ℕ)
    (hLS : ∀ (S0 : Finset (Fin m)) (j : ℕ), 1 ≤ j → H S0 j = Nat.card (IndPath j S0))
    (S0 : Finset (Fin m)) {j : ℕ} (hj : 1 ≤ j) :
    H S0 j = Nat.card (MonoParityMap j (Dg S0)) := by
  rw [hLS S0 j hj]; exact card_ind_eq hj

end DM3LG

open DM3LG in
#print axioms theorem11a_of_classical_inputs
