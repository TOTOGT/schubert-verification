import Mathlib

/-!
# LGPathBijection — the combinatorial core of Proposition 3.3 (LS-parity bijection)

Scratch module for the dm3-lab mathematical assistance project on
"Strict reciprocity for Schubert varieties in the Lagrangian Grassmannian".
Not part of Dan Hawkley's repository; no push, no contact.

SCOPE.  Unconditional combinatorics only.  The LS-path DATA of shape `j ω_m` is taken to be
exactly the objects whose admissibility Lemma 3.2 characterises (pairs of strictly nested
order ideals with rational times `a_i`, `2 j a_i ∈ ℤ`, and no diagonal box removed at odd `2 j a_i`).
Lemma 3.2 itself (the bond computation in type C, Lemma 3.1) and the facts (G1), (LS) are NOT
formalised here; they are the geometric bridge and remain open.

ENCODING.  A path is a finite set `cuts` of pairs `(v, τ)` with `v = 2 j a` an integer in `1 … 2j`
(the pair with `v = 2j` is the terminal direction, `a_s = 1`) and `τ` an order ideal (lower set).
`a = v / (2 j)`; `cut_value_iff` below proves that this is no restriction.
-/

namespace DM3LG

open Classical

variable {P : Type*} [PartialOrder P]

/-- LS-parity path data of level `j ≥ 1` on the poset `P` with diagonal set `D`. -/
@[ext]
structure LSPath (j : ℕ) (D : Set P) where
  cuts : Finset (ℕ × LowerSet P)
  range_ok : ∀ p ∈ cuts, 1 ≤ p.1 ∧ p.1 ≤ 2 * j
  terminal : ∃ p ∈ cuts, p.1 = 2 * j
  inj : ∀ p ∈ cuts, ∀ q ∈ cuts, p.1 = q.1 → p = q
  nested : ∀ p ∈ cuts, ∀ q ∈ cuts, p.1 < q.1 → q.2 < p.2
  parity : ∀ p ∈ cuts, ∀ q ∈ cuts, p.1 < q.1 → (∀ r ∈ cuts, ¬ (p.1 < r.1 ∧ r.1 < q.1)) →
    Odd p.1 → ∀ x ∈ D, x ∈ p.2 → x ∈ q.2

/-- Order-reversing maps `g : P → {0,…,2j}` (superlevel sets are ideals), even on `D`.
`monoEquiv` below converts to order-preserving maps via `g ↦ 2j − g`. -/
abbrev ParityMap (j : ℕ) (D : Set P) : Type _ :=
  {G : P → ℕ // Antitone G ∧ (∀ x, G x ≤ 2 * j) ∧ ∀ x ∈ D, Even (G x)}

/-- The rationals `a ∈ (0,1]` with `2 j a ∈ ℤ` are exactly `v / (2j)`, `v ∈ {1,…,2j}`. -/
theorem cut_value_iff (j : ℕ) (hj : 1 ≤ j) (a : ℚ) :
    (0 < a ∧ a ≤ 1 ∧ ∃ z : ℤ, 2 * (j : ℚ) * a = z) ↔
      ∃ v : ℕ, 1 ≤ v ∧ v ≤ 2 * j ∧ a = (v : ℚ) / (2 * j) := by
  have hj' : (0 : ℚ) < 2 * j := by positivity
  constructor
  · rintro ⟨h0, h1, z, hz⟩
    have hz0 : (0 : ℚ) < z := by rw [← hz]; positivity
    have hz1 : (z : ℚ) ≤ 2 * j := by rw [← hz]; nlinarith
    refine ⟨z.toNat, ?_, ?_, ?_⟩
    · have : (0 : ℤ) < z := by exact_mod_cast hz0
      omega
    · have : z ≤ 2 * (j : ℤ) := by exact_mod_cast hz1
      omega
    · have : (0 : ℤ) ≤ z := by
        have : (0 : ℤ) < z := by exact_mod_cast hz0
        omega
      have hc : ((z.toNat : ℤ) : ℚ) = (z : ℚ) := by rw [Int.toNat_of_nonneg this]
      have hc' : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by exact_mod_cast hc
      rw [hc', ← hz]; field_simp
  · rintro ⟨v, hv1, hv2, rfl⟩
    refine ⟨by positivity, ?_, (v : ℤ), ?_⟩
    · rw [div_le_one hj']; exact_mod_cast hv2
    · push_cast; field_simp

variable {j : ℕ} {D : Set P}

/-- depth of a box: the largest cut value whose ideal contains it (0 if none). -/
noncomputable def LSPath.depth (S : LSPath j D) (x : P) : ℕ :=
  S.cuts.sup (fun p => if x ∈ p.2 then p.1 else 0)

theorem LSPath.cuts_nonempty (S : LSPath j D) : S.cuts.Nonempty := by
  obtain ⟨p, hp, _⟩ := S.terminal; exact ⟨p, hp⟩

theorem LSPath.le_depth (S : LSPath j D) {x : P} {p : ℕ × LowerSet P} (hp : p ∈ S.cuts)
    (hx : x ∈ p.2) : p.1 ≤ S.depth x := by
  have h : (if x ∈ p.2 then p.1 else 0) ≤ S.cuts.sup (fun p : ℕ × LowerSet P => if x ∈ p.2 then p.1 else 0) :=
    Finset.le_sup (f := fun p : ℕ × LowerSet P => if x ∈ p.2 then p.1 else 0) hp
  rw [if_pos hx] at h
  exact h

theorem LSPath.depth_cases (S : LSPath j D) (x : P) :
    S.depth x = 0 ∨ ∃ p ∈ S.cuts, x ∈ p.2 ∧ S.depth x = p.1 := by
  obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup S.cuts S.cuts_nonempty
    (fun p : ℕ × LowerSet P => if x ∈ p.2 then p.1 else 0)
  unfold LSPath.depth
  by_cases hx : x ∈ p.2
  · right; exact ⟨p, hp, hx, by rw [hsup]; simp [hx]⟩
  · left; rw [hsup]; simp [hx]

theorem LSPath.depth_le (S : LSPath j D) (x : P) : S.depth x ≤ 2 * j := by
  rcases S.depth_cases x with h | ⟨p, hp, _, h⟩
  · omega
  · rw [h]; exact (S.range_ok p hp).2

/-- the ideal of a cut is the superlevel set of the depth. -/
theorem LSPath.mem_iff_le_depth (S : LSPath j D) {p : ℕ × LowerSet P} (hp : p ∈ S.cuts) (x : P) :
    x ∈ p.2 ↔ p.1 ≤ S.depth x := by
  refine ⟨S.le_depth hp, fun h => ?_⟩
  have h1 := (S.range_ok p hp).1
  rcases S.depth_cases x with h0 | ⟨q, hq, hxq, hd⟩
  · omega
  · rw [hd] at h
    rcases Nat.eq_or_lt_of_le h with he | hlt
    · have := S.inj p hp q hq he; rw [this]; exact hxq
    · have := S.nested p hp q hq hlt
      exact this.le hxq


theorem LSPath.exists_succ (S : LSPath j D) {p : ℕ × LowerSet P} (hp : p ∈ S.cuts)
    (hlt : p.1 < 2 * j) :
    ∃ q ∈ S.cuts, p.1 < q.1 ∧ ∀ r ∈ S.cuts, ¬ (p.1 < r.1 ∧ r.1 < q.1) := by
  obtain ⟨t, ht, ht2⟩ := S.terminal
  have hne : (S.cuts.filter (fun r => p.1 < r.1)).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨ht, by rw [ht2]; exact hlt⟩⟩
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image _ (fun r : ℕ × LowerSet P => r.1) hne
  rw [Finset.mem_filter] at hq
  refine ⟨q, hq.1, hq.2, fun r hr ⟨h1, h2⟩ => ?_⟩
  have := hmin r (Finset.mem_filter.mpr ⟨hr, h1⟩)
  omega

theorem LSPath.depth_anti (S : LSPath j D) : Antitone S.depth := by
  intro x y hxy
  rcases S.depth_cases y with h | ⟨p, hp, hy, hd⟩
  · omega
  · rw [hd]; exact S.le_depth hp (p.2.lower hxy hy)

theorem LSPath.depth_even (S : LSPath j D) {x : P} (hx : x ∈ D) : Even (S.depth x) := by
  rcases S.depth_cases x with h | ⟨p, hp, hxp, hd⟩
  · rw [h]; exact ⟨0, rfl⟩
  · rw [hd]
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hlt : p.1 < 2 * j := by
      have := (S.range_ok p hp).2
      rcases Nat.eq_or_lt_of_le this with h | h
      · exfalso
        rw [h] at hodd
        exact (Nat.not_odd_iff_even.mpr (even_two_mul j)) hodd
      · exact h
    obtain ⟨q, hq, hpq, hmin⟩ := S.exists_succ hp hlt
    have hxq := S.parity p hp q hq hpq hmin hodd x hx hxp
    have := S.le_depth hq hxq
    omega

/-- Path ↦ map. -/
noncomputable def LSPath.toMap (S : LSPath j D) : ParityMap j D :=
  ⟨S.depth, S.depth_anti, S.depth_le, fun _ hx => S.depth_even hx⟩

/-! ### The explicit inverse: cut values = positive attained values of `g`, together with `2j`. -/

/-- superlevel ideal `τ_v = {x | v ≤ g x}`. -/
def tau (G : P → ℕ) (hG : Antitone G) (v : ℕ) : LowerSet P :=
  ⟨{x | v ≤ G x}, fun _ _ hba ha => le_trans ha (hG hba)⟩

theorem mem_tau {G : P → ℕ} {hG : Antitone G} {v : ℕ} {x : P} : x ∈ tau G hG v ↔ v ≤ G x :=
  Iff.rfl

/-- the cut values `{v ∈ [1,2j] : v = 2j ∨ v attained by g}`. -/
noncomputable def cutVals (j : ℕ) (G : P → ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * j)).filter (fun v => v = 2 * j ∨ ∃ x, G x = v)

theorem mem_cutVals {j : ℕ} {G : P → ℕ} {v : ℕ} :
    v ∈ cutVals j G ↔ (1 ≤ v ∧ v ≤ 2 * j) ∧ (v = 2 * j ∨ ∃ x, G x = v) := by
  unfold cutVals
  rw [Finset.mem_filter, Finset.mem_Icc]

noncomputable def cutSet (j : ℕ) (G : P → ℕ) (hG : Antitone G) : Finset (ℕ × LowerSet P) :=
  (cutVals j G).image (fun v => (v, tau G hG v))

theorem mem_cutSet {j : ℕ} {G : P → ℕ} {hG : Antitone G} {p : ℕ × LowerSet P} :
    p ∈ cutSet j G hG ↔ ∃ v ∈ cutVals j G, (v, tau G hG v) = p := by
  unfold cutSet
  rw [Finset.mem_image]

/-- Map ↦ path (needs `j ≥ 1`). -/
noncomputable def ofMap (hj : 1 ≤ j) (G : ParityMap j D) : LSPath j D where
  cuts := cutSet j G.1 G.2.1
  range_ok := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := mem_cutSet.mp hp
    exact (mem_cutVals.mp hv).1
  terminal := by
    refine ⟨(2 * j, tau G.1 G.2.1 (2 * j)), mem_cutSet.mpr ⟨2 * j, ?_, rfl⟩, rfl⟩
    exact mem_cutVals.mpr ⟨⟨by omega, le_rfl⟩, Or.inl rfl⟩
  inj := by
    intro p hp q hq h
    obtain ⟨v, hv, rfl⟩ := mem_cutSet.mp hp
    obtain ⟨w, hw, rfl⟩ := mem_cutSet.mp hq
    have : v = w := h
    subst this; rfl
  nested := by
    intro p hp q hq hlt
    obtain ⟨v, hv, rfl⟩ := mem_cutSet.mp hp
    obtain ⟨w, hw, rfl⟩ := mem_cutSet.mp hq
    have hvw : v < w := hlt
    have hle : tau G.1 G.2.1 w ≤ tau G.1 G.2.1 v := fun x hx =>
      mem_tau.mpr (le_trans hvw.le (mem_tau.mp hx))
    have hw2 := (mem_cutVals.mp hw).1.2
    rcases (mem_cutVals.mp hv).2 with h | ⟨x, hx⟩
    · exfalso; omega
    · refine lt_of_le_of_ne hle (fun h => ?_)
      have hxv : x ∈ tau G.1 G.2.1 v := mem_tau.mpr hx.ge
      have h' : tau G.1 G.2.1 w = tau G.1 G.2.1 v := h
      have : x ∈ tau G.1 G.2.1 w := by rw [h']; exact hxv
      have := mem_tau.mp this
      omega
  parity := by
    intro p hp q hq hlt hadj hodd x hx hxp
    obtain ⟨v, hv, rfl⟩ := mem_cutSet.mp hp
    obtain ⟨w, hw, rfl⟩ := mem_cutSet.mp hq
    have hvw : v < w := hlt
    have hv1 := (mem_cutVals.mp hv).1
    have hxv : v ≤ G.1 x := (mem_tau (hG := G.2.1)).mp hxp
    have hev := G.2.2.2 x hx
    have hne : G.1 x ≠ v := by
      intro h
      rw [h] at hev
      exact (Nat.not_even_iff_odd.mpr hodd) hev
    have hvu : v < G.1 x := lt_of_le_of_ne hxv (Ne.symm hne)
    have hu : (G.1 x, tau G.1 G.2.1 (G.1 x)) ∈ cutSet j G.1 G.2.1 :=
      mem_cutSet.mpr ⟨G.1 x, mem_cutVals.mpr ⟨⟨by omega, G.2.2.1 x⟩, Or.inr ⟨x, rfl⟩⟩, rfl⟩
    have hh := hadj _ hu
    have hwu : w ≤ G.1 x := by
      by_contra hc
      exact hh ⟨hvu, by simp only []; omega⟩
    exact (mem_tau (hG := G.2.1)).mpr hwu


theorem depth_ofMap (hj : 1 ≤ j) (G : ParityMap j D) (x : P) : (ofMap hj G).depth x = G.1 x := by
  set S := ofMap hj G with hS
  have hge : G.1 x ≤ S.depth x := by
    by_cases h0 : G.1 x = 0
    · omega
    · have hmem : (G.1 x, tau G.1 G.2.1 (G.1 x)) ∈ S.cuts :=
        mem_cutSet.mpr ⟨G.1 x, mem_cutVals.mpr ⟨⟨by omega, G.2.2.1 x⟩, Or.inr ⟨x, rfl⟩⟩, rfl⟩
      exact S.le_depth hmem ((mem_tau (hG := G.2.1)).mpr le_rfl)
  have hle : S.depth x ≤ G.1 x := by
    rcases S.depth_cases x with h | ⟨p, hp, hxp, hd⟩
    · omega
    · obtain ⟨v, hv, rfl⟩ := mem_cutSet.mp hp
      have h1 : v ≤ G.1 x := (mem_tau (hG := G.2.1)).mp hxp
      have h2 : S.depth x = v := hd
      omega
  omega

theorem ofMap_toMap (hj : 1 ≤ j) (S : LSPath j D) : ofMap hj S.toMap = S := by
  apply LSPath.ext
  apply Finset.ext
  intro p
  change p ∈ cutSet j S.depth S.depth_anti ↔ p ∈ S.cuts
  constructor
  · intro hp
    obtain ⟨v, hv, rfl⟩ := mem_cutSet.mp hp
    obtain ⟨⟨hv1, hv2⟩, hv3⟩ := mem_cutVals.mp hv
    have : ∃ r ∈ S.cuts, r.1 = v := by
      rcases hv3 with h | ⟨x, hx⟩
      · obtain ⟨t, ht, ht2⟩ := S.terminal; exact ⟨t, ht, by omega⟩
      · rcases S.depth_cases x with h0 | ⟨r, hr, _, hd⟩
        · omega
        · exact ⟨r, hr, by omega⟩
    obtain ⟨r, hr, hr1⟩ := this
    have heq : (v, tau S.depth S.depth_anti v) = r := by
      refine Prod.ext hr1.symm (SetLike.ext fun x => ?_)
      rw [mem_tau (hG := S.depth_anti), S.mem_iff_le_depth hr x, hr1]
    rw [heq]; exact hr
  · intro hp
    have hr := S.range_ok p hp
    have hv : p.1 ∈ cutVals j S.depth := by
      rw [mem_cutVals]
      refine ⟨hr, ?_⟩
      rcases Nat.eq_or_lt_of_le hr.2 with h | hlt
      · exact Or.inl h
      · right
        obtain ⟨q, hq, hpq, hmin⟩ := S.exists_succ hp hlt
        have hlt2 : q.2 < p.2 := S.nested p hp q hq hpq
        have hex : ∃ x, x ∈ p.2 ∧ x ∉ q.2 := by
          by_contra hne
          apply not_le_of_gt hlt2
          intro y hy
          by_contra hyq
          exact hne ⟨y, hy, hyq⟩
        obtain ⟨x, hxp, hxq⟩ := hex
        have h1 : p.1 ≤ S.depth x := S.le_depth hp hxp
        have h2 : ¬ q.1 ≤ S.depth x := fun h => hxq ((S.mem_iff_le_depth hq x).mpr h)
        rcases S.depth_cases x with h0 | ⟨r, hr', _, hd⟩
        · omega
        · have := hmin r hr'
          exact ⟨x, by omega⟩
    refine mem_cutSet.mpr ⟨p.1, hv, ?_⟩
    exact Prod.ext rfl (SetLike.ext fun x => by
      rw [mem_tau (hG := S.depth_anti)]; exact (S.mem_iff_le_depth hp x).symm)

/-- **Proposition 3.3 (combinatorial core).**  For `j ≥ 1`, LS-parity path data and
order-reversing maps `g : P → {0,…,2j}` that are even on `D` are in explicit bijection. -/
noncomputable def pathEquiv (hj : 1 ≤ j) : LSPath j D ≃ ParityMap j D where
  toFun := LSPath.toMap
  invFun := ofMap hj
  left_inv := ofMap_toMap hj
  right_inv := fun G => Subtype.ext (funext fun x => depth_ofMap hj G x)

theorem card_paths_eq (hj : 1 ≤ j) : Nat.card (LSPath j D) = Nat.card (ParityMap j D) :=
  Nat.card_congr (pathEquiv hj)

/-- Order-preserving counted maps (the statement of Theorem 1.1(a)). -/
abbrev MonoParityMap (j : ℕ) (D : Set P) : Type _ :=
  {G : P → ℕ // Monotone G ∧ (∀ x, G x ≤ 2 * j) ∧ ∀ x ∈ D, Even (G x)}

/-- `g ↦ 2j − g` exchanges order-reversing and order-preserving parity maps. -/
def flipEquiv (j : ℕ) (D : Set P) : ParityMap j D ≃ MonoParityMap j D where
  toFun g := ⟨fun x => 2 * j - g.1 x,
    fun a b hab => Nat.sub_le_sub_left (g.2.1 hab) _,
    fun x => Nat.sub_le _ _,
    fun x hx => by
      obtain ⟨r, hr⟩ := g.2.2.2 x hx
      have := g.2.2.1 x
      show Even (2 * j - g.1 x)
      exact ⟨j - r, by omega⟩⟩
  invFun g := ⟨fun x => 2 * j - g.1 x,
    fun a b hab => Nat.sub_le_sub_left (g.2.1 hab) _,
    fun x => Nat.sub_le _ _,
    fun x hx => by
      obtain ⟨r, hr⟩ := g.2.2.2 x hx
      have := g.2.2.1 x
      show Even (2 * j - g.1 x)
      exact ⟨j - r, by omega⟩⟩
  left_inv g := Subtype.ext (funext fun x => by have := g.2.2.1 x; simp only []; omega)
  right_inv g := Subtype.ext (funext fun x => by have := g.2.2.1 x; simp only []; omega)

/-- **Proposition 3.3, stated for order-preserving maps.** -/
noncomputable def pathEquivMono (hj : 1 ≤ j) : LSPath j D ≃ MonoParityMap j D :=
  (pathEquiv hj).trans (flipEquiv j D)

/-- `j = 0`: there is exactly one counted map (the zero map); `LSPath 0 D` is empty because
a path of shape `0·ω_m` has no cut value in `[1,0]`, so this case is the trivial path and is
handled separately (as in the manuscript, where `h⁰(O(0)) = 1`). -/
theorem parityMap_zero_unique (D : Set P) : Nonempty (ParityMap 0 D) ∧ Subsingleton (ParityMap 0 D) := by
  refine ⟨⟨⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ _ => ⟨0, rfl⟩⟩⟩, ⟨fun a b => ?_⟩⟩
  exact Subtype.ext (funext fun x => by have := a.2.2.1 x; have := b.2.2.1 x; omega)

theorem lsPath_zero_empty (D : Set P) : IsEmpty (LSPath 0 D) :=
  ⟨fun S => by obtain ⟨p, hp, h⟩ := S.terminal; have := S.range_ok p hp; omega⟩

/-! ### Edge cases -/

/-- constant map with value `c`. -/
def constPM (j : ℕ) (D : Set P) (c : ℕ) (hc : c ≤ 2 * j) (he : Even c) : ParityMap j D :=
  ⟨fun _ => c, antitone_const, fun _ => hc, fun _ _ => he⟩

theorem ofMap_cuts (hj : 1 ≤ j) (G : ParityMap j D) : (ofMap hj G).cuts = cutSet j G.1 G.2.1 := rfl

theorem tau_const_le {c v : ℕ} (h : v ≤ c) :
    tau (fun _ : P => c) antitone_const v = ⊤ :=
  SetLike.ext fun x => by simp [mem_tau, h]

theorem tau_const_gt {c v : ℕ} (h : c < v) :
    tau (fun _ : P => c) antitone_const v = ⊥ :=
  SetLike.ext fun x => by simp [mem_tau]; omega

section Edge
variable (hj : 1 ≤ j)

/-- constant-zero map: the single cut `(2j, ∅)`. -/
theorem edge_const_zero :
    (ofMap hj (constPM j D 0 (Nat.zero_le _) ⟨0, rfl⟩)).cuts = {(2 * j, (⊥ : LowerSet P))} := by
  ext p
  rw [ofMap_cuts, mem_cutSet, Finset.mem_singleton]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨⟨h1, h2⟩, h | ⟨x, hx⟩⟩ := mem_cutVals.mp hv
    · subst h; exact Prod.ext rfl (tau_const_gt (c := 0) (v := 2 * j) (by omega))
    · have : (0 : ℕ) = v := hx
      omega
  · rintro rfl
    exact ⟨2 * j, mem_cutVals.mpr ⟨⟨by omega, le_rfl⟩, Or.inl rfl⟩,
      Prod.ext rfl (tau_const_gt (c := 0) (v := 2 * j) (by omega))⟩

/-- constant-`2j` map: the single cut `(2j, P)`. -/
theorem edge_const_top :
    (ofMap hj (constPM j D (2 * j) le_rfl ⟨j, by omega⟩)).cuts = {(2 * j, (⊤ : LowerSet P))} := by
  ext p
  rw [ofMap_cuts, mem_cutSet, Finset.mem_singleton]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨⟨h1, h2⟩, h | ⟨x, hx⟩⟩ := mem_cutVals.mp hv
    · subst h; exact Prod.ext rfl (tau_const_le le_rfl)
    · have : 2 * j = v := hx
      subst this; exact Prod.ext rfl (tau_const_le le_rfl)
  · rintro rfl
    exact ⟨2 * j, mem_cutVals.mpr ⟨⟨by omega, le_rfl⟩, Or.inl rfl⟩,
      Prod.ext rfl (tau_const_le le_rfl)⟩

/-- constant map with even value `0 < c < 2j` (a map NOT attaining `2j`): cuts `(c, P)` and
`(2j, ∅)`.  Needs `P` nonempty so that `c` is attained. -/
theorem edge_const_mid [Nonempty P] {c : ℕ} (hc0 : 0 < c) (hc : c < 2 * j) (he : Even c) :
    (ofMap hj (constPM j D c hc.le he)).cuts = {(c, (⊤ : LowerSet P)), (2 * j, (⊥ : LowerSet P))} := by
  obtain ⟨x0⟩ := ‹Nonempty P›
  ext p
  rw [ofMap_cuts, mem_cutSet]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨⟨h1, h2⟩, h | ⟨x, hx⟩⟩ := mem_cutVals.mp hv
    · right; subst h; exact Prod.ext rfl (tau_const_gt (by omega))
    · left
      have : c = v := hx
      subst this; exact Prod.ext rfl (tau_const_le le_rfl)
  · rintro (rfl | rfl)
    · exact ⟨c, mem_cutVals.mpr ⟨⟨by omega, hc.le⟩, Or.inr ⟨x0, rfl⟩⟩,
        Prod.ext rfl (tau_const_le le_rfl)⟩
    · exact ⟨2 * j, mem_cutVals.mpr ⟨⟨by omega, le_rfl⟩, Or.inl rfl⟩,
        Prod.ext rfl (tau_const_gt hc)⟩

/-- empty poset: exactly one path. -/
theorem edge_empty_poset (hj : 1 ≤ j) : Nat.card (LSPath j (∅ : Set Empty)) = 1 := by
  rw [card_paths_eq hj]
  have : Unique (ParityMap j (∅ : Set Empty)) :=
    ⟨⟨⟨fun x => x.elim, fun a => a.elim, fun x => x.elim, fun x _ => x.elim⟩⟩,
     fun a => Subtype.ext (funext fun x => x.elim)⟩
  exact Nat.card_unique

end Edge

end DM3LG

open DM3LG in
#print axioms cut_value_iff
open DM3LG in
#print axioms LSPath.depth_anti
open DM3LG in
#print axioms LSPath.depth_even
open DM3LG in
#print axioms depth_ofMap
open DM3LG in
#print axioms ofMap_toMap
open DM3LG in
#print axioms pathEquiv
open DM3LG in
#print axioms card_paths_eq
open DM3LG in
#print axioms pathEquivMono
open DM3LG in
#print axioms parityMap_zero_unique
open DM3LG in
#print axioms lsPath_zero_empty
open DM3LG in
#print axioms edge_const_zero
open DM3LG in
#print axioms edge_const_top
open DM3LG in
#print axioms edge_const_mid
open DM3LG in
#print axioms edge_empty_poset
open DM3LG in
#print axioms flipEquiv
