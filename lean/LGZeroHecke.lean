import LGBraidC

/-!
# LGZeroHecke — the 0-Hecke monoid and algebra of type `C_m`, and its action on `ℤ[Lat m]`

`H0 m` is the monoid presented by generators `T_i` and the relations
`T_i² = T_i`, commutation at non-adjacent nodes, the length-3 braid relation at ordinary
adjacent nodes and the length-4 relation at the terminal double bond.  The Demazure operators
`D_i` satisfy all of them (`LGBraidC`, `RankOne.D_idem`), hence define a monoid homomorphism
`H0 m →* End(ℤ[Lat m])` and an algebra homomorphism from the 0-Hecke algebra.

NOT claimed here: that `H0 m` is in bijection with the Weyl group (this is Matsumoto's
theorem, not available in Mathlib and not proved in this development).
-/
namespace DM3LG
open FreeMonoid

variable {m : ℕ}

/-- Defining relations of the 0-Hecke monoid of type `C_m`. -/
inductive ZHRel (m : ℕ) : FreeMonoid (Fin m) → FreeMonoid (Fin m) → Prop
  | idem (i : Fin m) : ZHRel m (of i * of i) (of i)
  | comm (i j : Fin m) (h : i.val + 1 < j.val) : ZHRel m (of i * of j) (of j * of i)
  | braid3 (i j : Fin m) (hj : j.val = i.val + 1) (hjs : j.val + 1 < m) :
      ZHRel m (of i * of j * of i) (of j * of i * of j)
  | braid4 (i j : Fin m) (hj : j.val = i.val + 1) (hjl : j.val + 1 = m) :
      ZHRel m (of i * of j * of i * of j) (of j * of i * of j * of i)

/-- The 0-Hecke monoid of type `C_m`. -/
abbrev H0 (m : ℕ) := PresentedMonoid (ZHRel m)

/-- Generator `T_i`. -/
abbrev Tgen (i : Fin m) : H0 m := PresentedMonoid.of (ZHRel m) i

/-- The Demazure operators as a function on generators, valued in `End_ℤ(ℤ[Lat m])`. -/
noncomputable def Dgen (i : Fin m) : Module.End ℤ (Lau m) := Dsimple i

lemma Dgen_rel : ∀ a b : FreeMonoid (Fin m), ZHRel m a b →
    FreeMonoid.lift Dgen a = FreeMonoid.lift Dgen b := by
  intro a b h
  cases h with
  | idem i =>
    simp only [map_mul, FreeMonoid.lift_eval_of]
    refine LinearMap.ext (fun f => ?_)
    exact (simpleRO i).D_idem (alphaC_ne_zero i) f
  | comm i j h =>
    simp only [map_mul, FreeMonoid.lift_eval_of]
    refine LinearMap.ext (fun f => ?_)
    exact D_comm_C i j h f
  | braid3 i j hj hjs =>
    simp only [map_mul, FreeMonoid.lift_eval_of]
    refine LinearMap.ext (fun f => ?_)
    exact D_braid3_C i j hj hjs f
  | braid4 i j hj hjl =>
    simp only [map_mul, FreeMonoid.lift_eval_of]
    refine LinearMap.ext (fun f => ?_)
    exact D_braid4_C i j hj hjl f

/-- The action of the 0-Hecke monoid on `ℤ[Lat m]` by Demazure operators. -/
noncomputable def zhHom : H0 m →* Module.End ℤ (Lau m) :=
  PresentedMonoid.lift Dgen Dgen_rel

lemma zhHom_of (i : Fin m) : zhHom (Tgen i) = Dsimple i := rfl

/-- The 0-Hecke algebra over `ℤ` (monoid algebra of the presented monoid). -/
abbrev ZeroHeckeAlg (m : ℕ) := MonoidAlgebra ℤ (H0 m)

/-- The 0-Hecke algebra action on `ℤ[Lat m]`. -/
noncomputable def zhAction : ZeroHeckeAlg m →ₐ[ℤ] Module.End ℤ (Lau m) :=
  MonoidAlgebra.lift ℤ (Module.End ℤ (Lau m)) (H0 m) zhHom

lemma zhAction_of (i : Fin m) :
    zhAction (MonoidAlgebra.of ℤ (H0 m) (Tgen i)) = Dsimple i := by
  simp [zhAction, zhHom_of]

lemma T_idem (i : Fin m) : Tgen i * Tgen i = Tgen i :=
  PresentedMonoid.mk_eq_mk_of_rel (ZHRel.idem i)

/-- The image of a word in `H0` acts as the word operator `Dword`. -/
lemma zhHom_word (L : List (Fin m)) :
    zhHom (PresentedMonoid.mk (ZHRel m) (FreeMonoid.ofList L)) = Dword L := by
  induction L with
  | nil => refine LinearMap.ext (fun f => ?_); simp [Dword]
  | cons i L ih =>
    have : (FreeMonoid.ofList (i :: L) : FreeMonoid (Fin m)) =
        FreeMonoid.of i * FreeMonoid.ofList L := rfl
    rw [this, map_mul, map_mul, ih]
    rfl

/-- Words equal in the 0-Hecke monoid (i.e. related by idempotence, commutation and braid moves)
give equal Demazure word operators. -/
theorem Dword_eq_of_H0 {a b : List (Fin m)}
    (h : PresentedMonoid.mk (ZHRel m) (FreeMonoid.ofList a) =
      PresentedMonoid.mk (ZHRel m) (FreeMonoid.ofList b)) : Dword a = Dword b := by
  rw [← zhHom_word, ← zhHom_word, h]

/-- The `q = 0` specialisation of the Iwahori–Hecke quadratic relation `(T-q)(T+1)=0`:
`T_i := D_i - 1` satisfies `T_i² = -T_i`.  (Established algebraic identity; it is only the
quadratic relation — we do not claim a full `q`-deformation here.) -/
lemma Hecke_q0_quadratic (i : Fin m) :
    (Dsimple i - 1) * (Dsimple i - 1) = -(Dsimple i - 1) := by
  have h : Dsimple i * Dsimple i = Dsimple i := by
    refine LinearMap.ext (fun f => ?_)
    exact (simpleRO i).D_idem (alphaC_ne_zero i) f
  noncomm_ring
  rw [h]; abel

end DM3LG
