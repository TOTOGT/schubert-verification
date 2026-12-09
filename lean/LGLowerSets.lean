import Mathlib
import LGRows

/-!
# LGLowerSets — order ideals of the shifted-diagram poset are shifted diagrams of orbit elements

Uses Dan Hawkley's `RltLg.IdealRows` (`rows_reconstruct`, `extracted_strict`, `rowLength`).
-/

namespace DM3LG

open RltLg.IdealRows

variable {m : ℕ}

theorem row_end_le (S : Finset (Fin m)) {a : ℕ} (ha : a < S.card) : a + rowLen S a ≤ m := by
  obtain ⟨t, ht, rfl⟩ := exists_rowIdx S ha
  rw [rowLen_at S ht]
  have hsub : S.filter (fun x => t < x) ⊆ Finset.Ioi t := by
    intro x hx; simp only [Finset.mem_filter] at hx; simpa using hx.2
  have h1 := Finset.card_le_card hsub
  rw [Fin.card_Ioi] at h1
  unfold rowIdx
  have := t.2
  omega

/-! Surjectivity: every bounded strict row function is `rowLen S`. -/
section Surj
variable (l : ℕ → ℕ)

open Classical in
noncomputable def Sof (m : ℕ) (l : ℕ → ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun t => ∃ a, l a = t.val + 1)

theorem strict_dec {l : ℕ → ℕ} (hs : StrictRows l) {a b : ℕ} (hab : a < b) (hb : 0 < l b) :
    l b < l a := by
  have := hs a b hab hb; omega

theorem rowIdx_Sof {l : ℕ → ℕ} (hs : StrictRows l) (hb : ∀ a, l a ≤ m) {a : ℕ} (ha : 0 < l a)
    (h : l a - 1 < m) : rowIdx (Sof m l) ⟨l a - 1, h⟩ = a := by
  set t : Fin m := ⟨l a - 1, h⟩ with ht
  let f : ℕ → Fin m := fun a' => if h' : l a' - 1 < m then ⟨l a' - 1, h'⟩ else t
  have hfilter : (Sof m l).filter (fun x => t < x) = (Finset.range a).image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Sof, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨a', ha'⟩, hx⟩
      have hx' : l a - 1 < x.val := hx
      have hlt : a' < a := by
        by_contra hc
        rcases Nat.eq_or_lt_of_le (not_lt.mp hc) with he | hlt
        · subst he; omega
        · have := strict_dec hs hlt (by omega)
          omega
      refine ⟨a', hlt, ?_⟩
      have : l a' - 1 < m := by omega
      simp only [f, dif_pos this]
      exact Fin.ext (by simp; omega)
    · rintro ⟨a', hlt, rfl⟩
      have hpos : 0 < l a' := by
        have := strict_dec hs hlt ha; omega
      have hm : l a' - 1 < m := by have := hb a'; omega
      simp only [f, dif_pos hm]
      refine ⟨⟨a', by show l a' = l a' - 1 + 1; omega⟩, ?_⟩
      have := strict_dec hs hlt ha
      show l a - 1 < l a' - 1
      omega
  unfold rowIdx
  rw [hfilter, Finset.card_image_of_injOn, Finset.card_range]
  intro a1 h1 a2 h2 heq
  have h1' := Finset.mem_range.mp h1
  have h2' := Finset.mem_range.mp h2
  have p1 : 0 < l a1 := by have := strict_dec hs h1' ha; omega
  have p2 : 0 < l a2 := by have := strict_dec hs h2' ha; omega
  have m1 : l a1 - 1 < m := by have := hb a1; omega
  have m2 : l a2 - 1 < m := by have := hb a2; omega
  simp only [f, dif_pos m1, dif_pos m2] at heq
  have e : l a1 - 1 = l a2 - 1 := by simpa using heq
  rcases lt_trichotomy a1 a2 with c | c | c
  · have := strict_dec hs c p2; omega
  · exact c
  · have := strict_dec hs c p1; omega

theorem rowLen_Sof {l : ℕ → ℕ} (hs : StrictRows l) (hb : ∀ a, l a ≤ m) (a : ℕ) :
    rowLen (Sof m l) a = l a := by
  have key : ∀ x ∈ Sof m l, ∃ a', 0 < l a' ∧ l a' = x.val + 1 ∧ rowIdx (Sof m l) x = a' := by
    intro x hx
    simp only [Sof, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨a', ha'⟩ := hx
    have hm : l a' - 1 < m := by omega
    refine ⟨a', by omega, ha', ?_⟩
    have := rowIdx_Sof hs hb (a := a') (by omega) hm
    have hx : (⟨l a' - 1, hm⟩ : Fin m) = x := Fin.ext (by simp; omega)
    rw [hx] at this; exact this
  unfold rowLen
  by_cases hpos : 0 < l a
  · have hm : l a - 1 < m := by have := hb a; omega
    set t : Fin m := ⟨l a - 1, hm⟩ with ht
    have htS : t ∈ Sof m l := by
      simp only [Sof, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, by show l a = l a - 1 + 1; omega⟩
    have : (Sof m l).filter (fun x => rowIdx (Sof m l) x = a) = {t} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, h⟩
        obtain ⟨a', _, h1, h2⟩ := key x hx
        have : a' = a := by omega
        subst this
        exact Fin.ext (by simp [ht]; omega)
      · rintro rfl
        exact ⟨htS, rowIdx_Sof hs hb hpos hm⟩
    rw [this]; simp [ht]; omega
  · have h0 : l a = 0 := by omega
    have : (Sof m l).filter (fun x => rowIdx (Sof m l) x = a) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx h
      obtain ⟨a', h1, _, h3⟩ := key x hx
      have : a' = a := by omega
      subst this; omega
    rw [this]; simp [h0]

theorem exists_S_of_strict {l : ℕ → ℕ} (hs : StrictRows l) (hb : ∀ a, l a ≤ m) :
    ∃ S : Finset (Fin m), rowLen S = l :=
  ⟨Sof m l, funext (rowLen_Sof hs hb)⟩

end Surj

/-! ### The poset `P_κ0` and its order ideals -/

/-- boxes of the shifted diagram of `S0` with the product order -/
abbrev P0 (S0 : Finset (Fin m)) := {x : ℕ × ℕ // x ∈ diag S0}

theorem diag_downward (S : Finset (Fin m)) : Downward (diag S) :=
  rows_downward _ (rowLen_strict S)

/-- the order ideal of `P0 S0` given by a sub-diagram -/
def lsOf (S0 S : Finset (Fin m)) : LowerSet (P0 S0) :=
  ⟨{x | x.1 ∈ diag S}, fun a b hba ha => by
    exact diag_downward S (y := a.1) ha hba.1 hba.2 b.2.1⟩

theorem mem_lsOf {S0 S : Finset (Fin m)} {x : P0 S0} : x ∈ lsOf S0 S ↔ x.1 ∈ diag S := Iff.rfl

theorem lowerSet_diag (S0 : Finset (Fin m)) (τ : LowerSet (P0 S0)) :
    ∃ S : Finset (Fin m), diag S ⊆ diag S0 ∧ τ = lsOf S0 S := by
  classical
  let I : Set (ℕ × ℕ) := Subtype.val '' (τ : Set (P0 S0))
  have hIsub : I ⊆ diag S0 := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have ht : Triangle I := fun x hx => (hIsub hx).1
  have hd : Downward I := by
    intro x y hy h1 h2 h3
    obtain ⟨z, hz, rfl⟩ := hy
    have hx : x ∈ diag S0 := diag_downward S0 z.2 h1 h2 h3
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    exact τ.lower (show (⟨x, hx⟩ : P0 S0) ≤ z from ⟨h1, h2⟩) hz
  have hbd : ∀ x ∈ I, x.2 < m := by
    intro x hx
    have h := hIsub hx
    have h2 : x.2 < x.1 + rowLen S0 x.1 := h.2
    have h1 : x.1 ≤ x.2 := h.1
    have hp : 0 < rowLen S0 x.1 := by omega
    have := row_end_le S0 ((rowLen_pos_iff S0 _).mp hp)
    omega
  have hrec := rows_reconstruct I m ht hd hbd
  have hstr := extracted_strict I m ht hd
  have hle : ∀ a, rowLength I m a ≤ m := by
    intro a
    apply rowLength_le_of_bound
    intro b hb _; omega
  obtain ⟨S, hS⟩ := exists_S_of_strict hstr hle
  have hdS : diag S = I := by unfold diag; rw [hS]; exact hrec
  refine ⟨S, by rw [hdS]; exact hIsub, ?_⟩
  apply LowerSet.ext
  ext x
  show x ∈ τ ↔ x.1 ∈ diag S
  rw [hdS]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    exact this ▸ hy

theorem lsOf_injective {S0 S S' : Finset (Fin m)} (h : diag S ⊆ diag S0) (h' : diag S' ⊆ diag S0)
    (e : lsOf S0 S = lsOf S0 S') : S = S' := by
  apply diag_injective
  ext x
  constructor
  · intro hx
    have := (SetLike.ext_iff.mp e ⟨x, h hx⟩).mp hx
    exact this
  · intro hx
    have := (SetLike.ext_iff.mp e ⟨x, h' hx⟩).mpr hx
    exact this

end DM3LG
