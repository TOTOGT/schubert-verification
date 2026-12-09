import Mathlib
import LGPathBijection
import LGAdmissible
import LGLowerSets

/-!
# LGLSEquiv — the independently defined LS paths ≃ the LS-parity model; composition with `pathEquiv`

`IndPath j S0` is the manuscript's definition of an LS path of shape `jω_m` with initial direction
`≤ κ(S0)`: a finite set of pairs `(a_i, τ_i)`, `a_i ∈ (0,1]` (the last one is `a_s = 1`), `τ_i` orbit
elements of `W/W_ω`, strictly decreasing in the Bruhat order along increasing `a`, an `a_i`-chain
between consecutive `τ_{i+1} < τ_i`, and `τ_1 ≤ κ`.  No parity condition occurs in the definition.

ENCODING CHOICE (not formalised): the sequence `(τ_1 > … > τ_s; a_1 < … < a_{s-1} < 1)` is
represented by the finite SET `{(a_i,τ_i)}` with `a_s := 1`; ordering the finite set by `a`
recovers the sequence.
-/

namespace DM3LG

variable {m : ℕ}

structure IndPath (j : ℕ) (S0 : Finset (Fin m)) where
  cuts : Finset (ℚ × Finset (Fin m))
  range_ok : ∀ p ∈ cuts, 0 < p.1 ∧ p.1 ≤ 1
  terminal : ∃ p ∈ cuts, p.1 = 1
  inj : ∀ p ∈ cuts, ∀ q ∈ cuts, p.1 = q.1 → p = q
  strict : ∀ p ∈ cuts, ∀ q ∈ cuts, p.1 < q.1 → Bru q.2 p.2 ∧ q.2 ≠ p.2
  chain : ∀ p ∈ cuts, ∀ q ∈ cuts, p.1 < q.1 → (∀ r ∈ cuts, ¬ (p.1 < r.1 ∧ r.1 < q.1)) →
    AChain j p.1 q.2 p.2
  init : ∀ p ∈ cuts, (∀ q ∈ cuts, p.1 ≤ q.1) → Bru p.2 S0

attribute [ext] IndPath

/-- diagonal boxes of the poset `P_κ` -/
def Dg (S0 : Finset (Fin m)) : Set (P0 S0) := {x | x.1.1 = x.1.2}

def vOf (j : ℕ) (a : ℚ) : ℕ := ⌊2 * (j : ℚ) * a⌋.toNat

section
variable {j : ℕ} {S0 : Finset (Fin m)}

theorem IndPath.succ_exists (I : IndPath j S0) {p : ℚ × Finset (Fin m)} (hp : p ∈ I.cuts)
    (hlt : p.1 < 1) :
    ∃ q ∈ I.cuts, p.1 < q.1 ∧ ∀ r ∈ I.cuts, ¬ (p.1 < r.1 ∧ r.1 < q.1) := by
  obtain ⟨t, ht, ht1⟩ := I.terminal
  have hne : (I.cuts.filter (fun r => p.1 < r.1)).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨ht, by rw [ht1]; exact hlt⟩⟩
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image _ (fun r : ℚ × Finset (Fin m) => r.1) hne
  rw [Finset.mem_filter] at hq
  refine ⟨q, hq.1, hq.2, fun r hr ⟨h1, h2⟩ => ?_⟩
  have := hmin r (Finset.mem_filter.mpr ⟨hr, h1⟩)
  exact absurd h2 (not_lt.mpr this)

/-- every `a_i` has `2 j a_i ∈ ℤ` (derived from the chain, not assumed) -/
theorem IndPath.int_of_mem (I : IndPath j S0) {p : ℚ × Finset (Fin m)} (hp : p ∈ I.cuts) :
    ∃ z : ℤ, 2 * (j : ℚ) * p.1 = z := by
  by_cases h1 : p.1 = 1
  · exact ⟨2 * j, by rw [h1]; push_cast; ring⟩
  · have hlt : p.1 < 1 := lt_of_le_of_ne (I.range_ok p hp).2 h1
    obtain ⟨q, hq, hpq, hadj⟩ := I.succ_exists hp hlt
    have hc := I.chain p hp q hq hpq hadj
    obtain ⟨z, hz, _⟩ := achain_necessary hc (I.strict p hp q hq hpq).2
    exact ⟨z, hz⟩

theorem IndPath.cast_vOf (I : IndPath j S0) {p : ℚ × Finset (Fin m)} (hp : p ∈ I.cuts)
    (hj : 1 ≤ j) : ((vOf j p.1 : ℕ) : ℚ) = 2 * (j : ℚ) * p.1 := by
  obtain ⟨z, hz⟩ := I.int_of_mem hp
  have hpos : (0 : ℚ) < 2 * (j : ℚ) * p.1 := by
    have : (0 : ℚ) < j := by exact_mod_cast hj
    have := (I.range_ok p hp).1
    positivity
  have hz0 : 0 ≤ z := by
    have : (0 : ℚ) < z := by rw [← hz]; exact hpos
    exact_mod_cast this.le
  have : vOf j p.1 = z.toNat := by unfold vOf; rw [hz, Int.floor_intCast]
  rw [this, hz]
  have h2 : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
  exact_mod_cast congrArg (fun w : ℤ => (w : ℚ)) h2

theorem IndPath.diag_le (I : IndPath j S0) : ∀ p ∈ I.cuts, diag p.2 ⊆ diag S0 := by
  obtain ⟨t, ht, _⟩ := I.terminal
  obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image I.cuts (fun r => r.1) ⟨t, ht⟩
  have h0 : Bru p0.2 S0 := I.init p0 hp0 (fun q hq => hmin q hq)
  intro p hp
  rcases (hmin p hp).eq_or_lt with h | h
  · have := I.inj p0 hp0 p hp h
    rw [← this]; exact diag_subset_of_bru h0
  · exact (diag_subset_of_bru (I.strict p0 hp0 p hp h).1).trans (diag_subset_of_bru h0)


theorem IndPath.vOf_lt_iff (I : IndPath j S0) (hj : 1 ≤ j) {p q : ℚ × Finset (Fin m)}
    (hp : p ∈ I.cuts) (hq : q ∈ I.cuts) : vOf j p.1 < vOf j q.1 ↔ p.1 < q.1 := by
  have h1 := I.cast_vOf hp hj
  have h2 := I.cast_vOf hq hj
  have hjq : (0 : ℚ) < 2 * (j : ℚ) := by
    have : (0 : ℚ) < j := by exact_mod_cast hj
    positivity
  constructor
  · intro h
    have : ((vOf j p.1 : ℕ) : ℚ) < ((vOf j q.1 : ℕ) : ℚ) := by exact_mod_cast h
    rw [h1, h2] at this
    exact lt_of_mul_lt_mul_left this hjq.le
  · intro h
    have : 2 * (j : ℚ) * p.1 < 2 * (j : ℚ) * q.1 := mul_lt_mul_of_pos_left h hjq
    rw [← h1, ← h2] at this
    exact_mod_cast this

theorem IndPath.vOf_eq_iff (I : IndPath j S0) (hj : 1 ≤ j) {p q : ℚ × Finset (Fin m)}
    (hp : p ∈ I.cuts) (hq : q ∈ I.cuts) : vOf j p.1 = vOf j q.1 ↔ p.1 = q.1 := by
  constructor
  · intro h
    rcases lt_trichotomy p.1 q.1 with c | c | c
    · have := (I.vOf_lt_iff hj hp hq).mpr c; omega
    · exact c
    · have := (I.vOf_lt_iff hj hq hp).mpr c; omega
  · intro h; rw [h]

theorem lsOf_lt {q p : Finset (Fin m)} (hb : Bru q p) (hne : q ≠ p) (hp : diag p ⊆ diag S0) :
    lsOf S0 q < lsOf S0 p := by
  have hsub := diag_subset_of_bru hb
  refine lt_of_le_of_ne (fun x hx => hsub hx) (fun e => hne ?_)
  exact lsOf_injective (hsub.trans hp) hp e

open Classical in
/-- independent LS paths ⟶ LS-parity data -/
noncomputable def IndPath.toLS (hj : 1 ≤ j) (I : IndPath j S0) : LSPath j (Dg S0) where
  cuts := I.cuts.image (fun p => (vOf j p.1, lsOf S0 p.2))
  range_ok := by
    intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    have hc := I.cast_vOf hp hj
    have h0 := (I.range_ok p hp).1
    have h1 := (I.range_ok p hp).2
    have hjq : (0 : ℚ) < j := by exact_mod_cast hj
    constructor
    · by_contra hcon
      have : vOf j p.1 = 0 := by omega
      rw [this] at hc
      simp at hc
      rcases hc with h | h
      · omega
      · linarith
    · have : ((vOf j p.1 : ℕ) : ℚ) ≤ 2 * (j : ℚ) := by rw [hc]; nlinarith
      exact_mod_cast this
  terminal := by
    obtain ⟨p, hp, hp1⟩ := I.terminal
    refine ⟨(vOf j p.1, lsOf S0 p.2), Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    have hc := I.cast_vOf hp hj
    show vOf j p.1 = 2 * j
    have : ((vOf j p.1 : ℕ) : ℚ) = ((2 * j : ℕ) : ℚ) := by rw [hc, hp1]; push_cast; ring
    exact_mod_cast this
  inj := by
    intro p' hp' q' hq' h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    have := I.inj p hp q hq ((I.vOf_eq_iff hj hp hq).mp h)
    rw [this]
  nested := by
    intro p' hp' q' hq' h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    have hlt : p.1 < q.1 := (I.vOf_lt_iff hj hp hq).mp h
    obtain ⟨hb, hne⟩ := I.strict p hp q hq hlt
    exact lsOf_lt hb hne (I.diag_le p hp)
  parity := by
    intro p' hp' q' hq' hlt hadj hodd x hx hxp
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    have hlt' : p.1 < q.1 := (I.vOf_lt_iff hj hp hq).mp hlt
    have hadj' : ∀ r ∈ I.cuts, ¬ (p.1 < r.1 ∧ r.1 < q.1) := by
      intro r hr ⟨h1, h2⟩
      exact hadj _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
        ⟨(I.vOf_lt_iff hj hp hr).mpr h1, (I.vOf_lt_iff hj hr hq).mpr h2⟩
    have hc := I.chain p hp q hq hlt' hadj'
    obtain ⟨z, hz, hpar⟩ := achain_necessary hc (I.strict p hp q hq hlt').2
    have hzv : ((vOf j p.1 : ℕ) : ℤ) = z := by
      have := I.cast_vOf hp hj
      rw [hz] at this
      exact_mod_cast this
    have hoddz : Odd z := by
      rw [← hzv]; obtain ⟨k, hk⟩ := hodd; exact ⟨k, by exact_mod_cast hk⟩
    by_contra hxq
    exact hpar hoddz x.1 hxp hxq hx


end

section Back
variable {j : ℕ} {S0 : Finset (Fin m)}

open Classical in
/-- a chosen sub-diagram realising an order ideal -/
noncomputable def Sτ (S0 : Finset (Fin m)) (τ : LowerSet (P0 S0)) : Finset (Fin m) :=
  Classical.choose (lowerSet_diag S0 τ)

theorem Sτ_spec (τ : LowerSet (P0 S0)) :
    diag (Sτ S0 τ) ⊆ diag S0 ∧ τ = lsOf S0 (Sτ S0 τ) :=
  Classical.choose_spec (lowerSet_diag S0 τ)

theorem Sτ_lt {q p : LowerSet (P0 S0)} (h : q < p) :
    Bru (Sτ S0 q) (Sτ S0 p) ∧ Sτ S0 q ≠ Sτ S0 p := by
  obtain ⟨hq1, hq2⟩ := Sτ_spec q
  obtain ⟨hp1, hp2⟩ := Sτ_spec p
  constructor
  · apply bru_of_diag_subset
    intro x hx
    have h1 : (⟨x, hq1 hx⟩ : P0 S0) ∈ q := by rw [hq2]; exact hx
    have h2 : (⟨x, hq1 hx⟩ : P0 S0) ∈ p := h.le h1
    rw [hp2] at h2; exact h2
  · intro e
    apply h.ne
    rw [hq2, hp2, e]

theorem ratio_lt (hj : 1 ≤ j) (a b : ℕ) :
    (a : ℚ) / (2 * (j : ℚ)) < (b : ℚ) / (2 * (j : ℚ)) ↔ a < b := by
  have hjq : (0 : ℚ) < 2 * (j : ℚ) := by
    have : (0 : ℚ) < j := by exact_mod_cast hj
    positivity
  rw [div_lt_div_iff_of_pos_right hjq]; exact_mod_cast Iff.rfl

open Classical in
/-- LS-parity data ⟶ independent LS paths -/
noncomputable def ofLS (hj : 1 ≤ j) (L : LSPath j (Dg S0)) : IndPath j S0 where
  cuts := L.cuts.image (fun p => ((p.1 : ℚ) / (2 * (j : ℚ)), Sτ S0 p.2))
  range_ok := by
    intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    have hjq : (0 : ℚ) < 2 * (j : ℚ) := by
      have : (0 : ℚ) < j := by exact_mod_cast hj
      positivity
    have h1 := (L.range_ok p hp).1
    have h2 := (L.range_ok p hp).2
    refine ⟨div_pos (by exact_mod_cast h1) hjq, ?_⟩
    rw [div_le_one hjq]; exact_mod_cast h2
  terminal := by
    obtain ⟨p, hp, hp1⟩ := L.terminal
    refine ⟨_, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    show (p.1 : ℚ) / (2 * (j : ℚ)) = 1
    have hjq : (2 : ℚ) * (j : ℚ) ≠ 0 := by
      have : (0 : ℚ) < j := by exact_mod_cast hj
      positivity
    rw [hp1]; push_cast; field_simp
  inj := by
    intro p' hp' q' hq' h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    have hjq : (2 : ℚ) * (j : ℚ) ≠ 0 := by
      have : (0 : ℚ) < j := by exact_mod_cast hj
      positivity
    have h' : (p.1 : ℚ) = q.1 := by
      have := h
      simp only at this
      field_simp at this; exact this
    have := L.inj p hp q hq (by exact_mod_cast h')
    rw [this]
  strict := by
    intro p' hp' q' hq' h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    have h' : p.1 < q.1 := (ratio_lt hj _ _).mp h
    exact Sτ_lt (L.nested p hp q hq h')
  chain := by
    intro p' hp' q' hq' hlt hadj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    have hlt' : p.1 < q.1 := (ratio_lt hj _ _).mp hlt
    have hadj' : ∀ r ∈ L.cuts, ¬ (p.1 < r.1 ∧ r.1 < q.1) := by
      intro r hr ⟨h1, h2⟩
      exact hadj _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
        ⟨(ratio_lt hj _ _).mpr h1, (ratio_lt hj _ _).mpr h2⟩
    obtain ⟨hb, hne⟩ := Sτ_lt (L.nested p hp q hq hlt')
    obtain ⟨hq1, hq2⟩ := Sτ_spec q.2
    obtain ⟨hp1, hp2⟩ := Sτ_spec p.2
    have hjq : (2 : ℚ) * (j : ℚ) ≠ 0 := by
      have : (0 : ℚ) < j := by exact_mod_cast hj
      positivity
    refine achain_sufficient (diag_subset_of_bru hb) (p.1 : ℤ) ?_ ?_
    · show 2 * (j : ℚ) * ((p.1 : ℚ) / (2 * (j : ℚ))) = ((p.1 : ℤ) : ℚ)
      push_cast; field_simp
    · intro hodd x hx hxq hxd
      have hodd' : Odd p.1 := by
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k.toNat, by omega⟩
      have hy : (⟨x, hp1 hx⟩ : P0 S0) ∈ p.2 := by rw [hp2]; exact hx
      have := L.parity p hp q hq hlt' hadj' hodd' ⟨x, hp1 hx⟩ hxd hy
      rw [hq2] at this
      exact hxq this
  init := by
    intro p' hp' _
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    exact bru_of_diag_subset (Sτ_spec p.2).1

open Classical in
theorem toLS_ofLS (hj : 1 ≤ j) (L : LSPath j (Dg S0)) : (ofLS hj L).toLS hj = L := by
  apply LSPath.ext
  have hjq : (2 : ℚ) * (j : ℚ) ≠ 0 := by
    have : (0 : ℚ) < j := by exact_mod_cast hj
    positivity
  show Finset.image _ (Finset.image _ L.cuts) = L.cuts
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := L.cuts)]
  apply Finset.image_congr
  intro p _
  refine Prod.ext ?_ ?_
  · show vOf j ((p.1 : ℚ) / (2 * (j : ℚ))) = p.1
    unfold vOf
    have : 2 * (j : ℚ) * ((p.1 : ℚ) / (2 * (j : ℚ))) = ((p.1 : ℤ) : ℚ) := by
      push_cast; field_simp
    rw [this, Int.floor_intCast]; simp
  · exact (Sτ_spec p.2).2.symm

open Classical in
theorem ofLS_toLS (hj : 1 ≤ j) (I : IndPath j S0) : ofLS hj (I.toLS hj) = I := by
  apply IndPath.ext
  show Finset.image _ (Finset.image _ I.cuts) = I.cuts
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := I.cuts)]
  apply Finset.image_congr
  intro p hp
  have hp' : p ∈ I.cuts := hp
  refine Prod.ext ?_ ?_
  · show ((vOf j p.1 : ℕ) : ℚ) / (2 * (j : ℚ)) = p.1
    have hjq : (2 : ℚ) * (j : ℚ) ≠ 0 := by
      have : (0 : ℚ) < j := by exact_mod_cast hj
      positivity
    rw [I.cast_vOf hp' hj]; field_simp
  · show Sτ S0 (lsOf S0 p.2) = p.2
    obtain ⟨h1, h2⟩ := Sτ_spec (lsOf S0 p.2)
    exact (lsOf_injective h1 (I.diag_le p hp') h2.symm)

/-- **The manuscript's LS paths (defined through Bruhat chains and bonds) are in bijection with the
LS-parity data.** -/
noncomputable def indEquiv (hj : 1 ≤ j) : IndPath j S0 ≃ LSPath j (Dg S0) where
  toFun := IndPath.toLS hj
  invFun := ofLS hj
  left_inv := ofLS_toLS hj
  right_inv := toLS_ofLS hj

/-- **Proposition 3.3, independent form**: LS paths of shape `jω_m` with initial direction `≤ κ`
are in bijection with order-reversing maps `P_κ → {0,…,2j}` even on diagonal boxes. -/
noncomputable def indEquivParity (hj : 1 ≤ j) : IndPath j S0 ≃ ParityMap j (Dg S0) :=
  (indEquiv hj).trans (pathEquiv hj)

/-- and with the order-preserving maps `G = 2j − g` of Theorem 1.1(a). -/
noncomputable def indEquivMono (hj : 1 ≤ j) : IndPath j S0 ≃ MonoParityMap j (Dg S0) :=
  (indEquiv hj).trans (pathEquivMono hj)

theorem card_ind_eq (hj : 1 ≤ j) :
    Nat.card (IndPath j S0) = Nat.card (MonoParityMap j (Dg S0)) :=
  Nat.card_congr (indEquivMono hj)

end Back

end DM3LG

open DM3LG in
#print axioms indEquiv
open DM3LG in
#print axioms indEquivMono
open DM3LG in
#print axioms card_ind_eq
open DM3LG in
#print axioms IndPath.toLS
