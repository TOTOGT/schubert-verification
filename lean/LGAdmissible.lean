import Mathlib
import LGRows

/-!
# LGAdmissible — Lemma 3.2: a-chains in the Bruhat order on `W/W_ω` for the shape `jω`

DEFINITIONS (independent of the LS-parity model).  For `λ = jω`, `a ∈ ℚ`:
* a *step* of an `a`-chain from `S` up to `U` is a Bruhat cover `U = s_β S` (length `+1`)
  such that `a · ⟨S(λ), β^∨⟩ ∈ ℤ`, where `S(λ) = j · ofSet S` is the orbit element of `λ`
  and the pairing is the one of `LGTypeC`;
* an `a`-chain is a finite sequence of steps.
Nothing here mentions parity.  Lemma 3.2 is *derived* from Lemma 3.1 (bond 1 / bond 2).
-/

namespace DM3LG

open RltLg.IdealRows

variable {m : ℕ}

def AStep (j : ℕ) (a : ℚ) (S U : Finset (Fin m)) : Prop :=
  ∃ β : PRoot m, ofSet U = refl β (ofSet S) ∧ ell (ofSet U) = ell (ofSet S) + 1 ∧
    ∃ z : ℤ, a * pair ((j : ℚ) • ofSet S) β = z

/-- `a`-chain going up from `S` to `U` (the manuscript's chain goes down from `U` to `S`). -/
def AChain (j : ℕ) (a : ℚ) : Finset (Fin m) → Finset (Fin m) → Prop :=
  Relation.ReflTransGen (AStep j a)

/-- A step is a cover together with an integrality condition depending only on whether the added
box is diagonal (bond 1) or not (bond 2). -/
theorem astep_iff_cov {j : ℕ} {a : ℚ} {S U : Finset (Fin m)} :
    AStep j a S U ↔ ∃ x : ℕ × ℕ, x ∉ diag S ∧ diag U = insert x (diag S) ∧ Cov S U ∧
      (x.1 = x.2 → ∃ z : ℤ, a * j = z) ∧ (x.1 ≠ x.2 → ∃ z : ℤ, 2 * j * a = z) := by
  constructor
  · rintro ⟨β, hT, hell, z0, hz0⟩
    obtain ⟨x, hx, hd, hb⟩ := lemma31 hT hell
    refine ⟨x, hx, hd, ⟨β, hT, hell⟩, fun hxd => ⟨z0, ?_⟩, fun hxd => ⟨z0, ?_⟩⟩
    · rw [pair_smul, hb, if_pos hxd] at hz0; rw [← hz0]; ring
    · rw [pair_smul, hb, if_neg hxd] at hz0; rw [← hz0]; ring
  · rintro ⟨x, hx, hd, ⟨β, hT, hell⟩, h1, h2⟩
    obtain ⟨x', hx', hd', hb⟩ := lemma31 hT hell
    have hxx : x' = x := by
      have h3 : x' ∈ diag U := by rw [hd']; exact Set.mem_insert _ _
      rw [hd] at h3
      rcases h3 with h3 | h3
      · exact h3
      · exact absurd h3 hx'
    subst hxx
    refine ⟨β, hT, hell, ?_⟩
    rw [pair_smul, hb]
    by_cases hxd : x'.1 = x'.2
    · obtain ⟨z, hz⟩ := h1 hxd
      exact ⟨z, by rw [if_pos hxd, ← hz]; ring⟩
    · obtain ⟨z, hz⟩ := h2 hxd
      exact ⟨z, by rw [if_neg hxd, ← hz]; ring⟩

/-- necessary conditions of an `a`-chain (integrality + parity), derived from the bonds -/
theorem achain_necessary {j : ℕ} {a : ℚ} {S U : Finset (Fin m)} (h : AChain j a S U) (hne : S ≠ U) :
    ∃ z : ℤ, 2 * j * a = z ∧ (Odd z → ∀ x ∈ diag U, x ∉ diag S → x.1 ≠ x.2) := by
  have key : S = U ∨ ∃ z : ℤ, 2 * j * a = z ∧
      (Odd z → ∀ x ∈ diag U, x ∉ diag S → x.1 ≠ x.2) := by
    clear hne
    induction h with
    | refl => exact Or.inl rfl
    | @tail b c _ hstep ih =>
      obtain ⟨x, hx, hd, _, h1, h2⟩ := astep_iff_cov.mp hstep
      right
      rcases ih with rfl | ⟨z, hz, hpar⟩
      · by_cases hxd : x.1 = x.2
        · obtain ⟨z0, hz0⟩ := h1 hxd
          refine ⟨2 * z0, by push_cast; rw [← hz0]; ring, fun hodd y hy hyS => ?_⟩
          exfalso
          exact (Int.not_odd_iff_even.mpr ⟨z0, by ring⟩) hodd
        · obtain ⟨z0, hz0⟩ := h2 hxd
          refine ⟨z0, hz0, fun _ y hy hyS => ?_⟩
          rw [hd] at hy
          rcases hy with rfl | hy
          · exact hxd
          · exact absurd hy hyS
      · refine ⟨z, hz, fun hodd y hy hyS => ?_⟩
        rw [hd] at hy
        rcases hy with rfl | hy
        · by_contra hxd
          have hxd' : y.1 = y.2 := hxd
          obtain ⟨z0, hz0⟩ := h1 hxd'
          have : (z : ℚ) = ((2 * z0 : ℤ) : ℚ) := by push_cast; rw [← hz, ← hz0]; ring
          have hzz : z = 2 * z0 := by exact_mod_cast this
          exact (Int.not_odd_iff_even.mpr ⟨z0, by omega⟩) hodd
        · exact hpar hodd y hy hyS
  exact key.resolve_left hne

/-- sufficiency: integrality and parity give an `a`-chain (a saturated chain avoiding the
bond-1 covers when `2ja` is odd) -/
theorem achain_sufficient {j : ℕ} {a : ℚ} {small big : Finset (Fin m)}
    (hsub : diag small ⊆ diag big) (z : ℤ) (hz : 2 * j * a = z)
    (hpar : Odd z → ∀ x ∈ diag big, x ∉ diag small → x.1 ≠ x.2) : AChain j a small big := by
  have key : ∀ n : ℕ, ∀ S : Finset (Fin m), tot big ≤ tot S + n → diag small ⊆ diag S →
      diag S ⊆ diag big → AChain j a S big := by
    intro n
    induction n with
    | zero =>
      intro S hM h1 h2
      by_cases hST : S = big
      · subst hST; exact Relation.ReflTransGen.refl
      · obtain ⟨U, hU, hUT⟩ := add_box h2 hST
        have := tot_mono hUT
        have := tot_cov hU
        omega
    | succ n ih =>
      intro S hM h1 h2
      by_cases hST : S = big
      · subst hST; exact Relation.ReflTransGen.refl
      · obtain ⟨U, hU, hUT⟩ := add_box h2 hST
        have hc := tot_cov hU
        obtain ⟨β, hT, hell⟩ := hU
        obtain ⟨x, hx, hd, hb⟩ := lemma31 hT hell
        have hxbig : x ∈ diag big := hUT (by rw [hd]; exact Set.mem_insert _ _)
        have hxsm : x ∉ diag small := fun h => hx (h1 h)
        have hstep : AStep j a S U := by
          refine astep_iff_cov.mpr ⟨x, hx, hd, ⟨β, hT, hell⟩, fun hxd => ?_, fun hxd => ⟨z, hz⟩⟩
          · have hev : ¬ Odd z := fun ho => hpar ho x hxbig hxsm hxd
            obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp hev
            refine ⟨k, ?_⟩
            have : (z : ℚ) = (k : ℚ) + k := by exact_mod_cast hk
            have h2' : (2 : ℚ) * (j * a) = k + k := by rw [← this, ← hz]; ring
            linarith
        exact Relation.ReflTransGen.head hstep
          (ih U (by omega) (h1.trans (diag_subset_of_cov ⟨β, hT, hell⟩)) hUT)
  exact key (tot big) small (Nat.le_add_left _ _) subset_rfl hsub

/-- **Lemma 3.2.**  For `small ⊊ big` (shifted diagrams, i.e. `τ_i ⊋ τ_{i+1}`) and `a ∈ ℚ`,
there is an `a`-chain between them iff `2ja ∈ ℤ` and, when `2ja` is odd, `D(big) ∖ D(small)` has no
diagonal box. -/
theorem lemma32 {j : ℕ} {a : ℚ} {small big : Finset (Fin m)}
    (hsub : diag small ⊆ diag big) (hne : small ≠ big) :
    AChain j a small big ↔
      ∃ z : ℤ, 2 * j * a = z ∧ (Odd z → ∀ x ∈ diag big, x ∉ diag small → x.1 ≠ x.2) := by
  constructor
  · intro h; exact achain_necessary h hne
  · rintro ⟨z, hz, hpar⟩; exact achain_sufficient hsub z hz hpar

end DM3LG

open DM3LG in
#print axioms lemma32
open DM3LG in
#print axioms astep_iff_cov
