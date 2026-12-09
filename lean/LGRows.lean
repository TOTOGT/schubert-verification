import Mathlib
import IdealRows
import LGTypeC

/-!
# LGRows — shifted diagrams of orbit elements, and Lemma 3.1(b),(c)

`S ⊆ Fin m` is the set of parts (`t ↔ part t+1`).  The row of the part `t` is
`rowIdx S t = #{x ∈ S : x > t}` (parts are listed in decreasing order), the shifted diagram is
Dan Hawkley's `RltLg.IdealRows.Rows (rowLen S)`, i.e. `{(a,b) : a ≤ b < a + rowLen S a}`
(manuscript: `D(κ) = {(a,b) : 0 ≤ a < ℓ, a ≤ b ≤ a + κ_{a+1} − 1}`).
-/

namespace DM3LG

open RltLg.IdealRows

variable {m : ℕ}

def rowIdx (S : Finset (Fin m)) (t : Fin m) : ℕ := (S.filter (fun x => t < x)).card

def rowLen (S : Finset (Fin m)) (a : ℕ) : ℕ :=
  (S.filter (fun t => rowIdx S t = a)).sup (fun t => t.val + 1)

/-- shifted diagram `D(κ(μ))` of the orbit element `ofSet S` -/
def diag (S : Finset (Fin m)) : Set (ℕ × ℕ) := Rows (rowLen S)

theorem rowIdx_anti (S : Finset (Fin m)) {x y : Fin m} (h : x ≤ y) : rowIdx S y ≤ rowIdx S x := by
  unfold rowIdx
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, lt_of_le_of_lt h hz.2⟩

theorem rowIdx_lt (S : Finset (Fin m)) {x y : Fin m} (hy : y ∈ S) (h : x < y) :
    rowIdx S y < rowIdx S x := by
  unfold rowIdx
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨y, by simp [hy, h], by simp⟩
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans h hz.2⟩

theorem rowIdx_inj (S : Finset (Fin m)) {x y : Fin m} (hx : x ∈ S) (hy : y ∈ S)
    (h : rowIdx S x = rowIdx S y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · have := rowIdx_lt S hy h1; omega
  · exact h1
  · have := rowIdx_lt S hx h1; omega

theorem rowIdx_lt_card (S : Finset (Fin m)) {t : Fin m} (ht : t ∈ S) : rowIdx S t < S.card := by
  unfold rowIdx
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨t, ht, by simp⟩

theorem exists_rowIdx (S : Finset (Fin m)) {a : ℕ} (ha : a < S.card) :
    ∃ t ∈ S, rowIdx S t = a := by
  have hsub : S.image (rowIdx S) ⊆ Finset.range S.card := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (rowIdx_lt_card S ht)
  have hcard : (S.image (rowIdx S)).card = S.card :=
    Finset.card_image_of_injOn (fun x hx y hy h => rowIdx_inj S hx hy h)
  have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  have : a ∈ S.image (rowIdx S) := by rw [heq]; exact Finset.mem_range.mpr ha
  obtain ⟨t, ht, h⟩ := Finset.mem_image.mp this
  exact ⟨t, ht, h⟩

theorem rowLen_at (S : Finset (Fin m)) {t : Fin m} (ht : t ∈ S) :
    rowLen S (rowIdx S t) = t.val + 1 := by
  unfold rowLen
  have : S.filter (fun x => rowIdx S x = rowIdx S t) = {t} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, h⟩; exact rowIdx_inj S hx ht h
    · rintro rfl; exact ⟨ht, rfl⟩
  rw [this]; simp

theorem rowLen_zero (S : Finset (Fin m)) {a : ℕ} (ha : S.card ≤ a) : rowLen S a = 0 := by
  unfold rowLen
  have : S.filter (fun x => rowIdx S x = a) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hx h
    have := rowIdx_lt_card S hx
    omega
  rw [this]; simp

theorem rowLen_pos_iff (S : Finset (Fin m)) (a : ℕ) : 0 < rowLen S a ↔ a < S.card := by
  constructor
  · intro h
    by_contra hc
    have := rowLen_zero S (not_lt.mp hc)
    omega
  · intro h
    obtain ⟨t, ht, rfl⟩ := exists_rowIdx S h
    rw [rowLen_at S ht]; omega

theorem rowLen_le (S : Finset (Fin m)) (a : ℕ) : rowLen S a ≤ m := by
  by_cases h : a < S.card
  · obtain ⟨t, ht, rfl⟩ := exists_rowIdx S h
    rw [rowLen_at S ht]; exact t.2
  · rw [rowLen_zero S (not_lt.mp h)]; exact Nat.zero_le _

theorem mem_iff_rowLen (S : Finset (Fin m)) (t : Fin m) :
    t ∈ S ↔ ∃ a, rowLen S a = t.val + 1 := by
  constructor
  · intro ht; exact ⟨_, rowLen_at S ht⟩
  · rintro ⟨a, ha⟩
    have hp : 0 < rowLen S a := by omega
    obtain ⟨t', ht', rfl⟩ := exists_rowIdx S ((rowLen_pos_iff S a).mp hp)
    rw [rowLen_at S ht'] at ha
    have : t' = t := Fin.ext (by omega)
    exact this ▸ ht'

theorem rowLen_injective {S T : Finset (Fin m)} (h : rowLen S = rowLen T) : S = T := by
  ext t
  rw [mem_iff_rowLen S, mem_iff_rowLen T, h]

theorem diag_injective {S T : Finset (Fin m)} (h : diag S = diag T) : S = T :=
  rowLen_injective (rows_injective h)

/-- the shifted-diagram rows are strictly nested (shifted-diagram condition) -/
theorem rowLen_strict (S : Finset (Fin m)) : StrictRows (rowLen S) := by
  intro a b hab hb
  have hbS := (rowLen_pos_iff S b).mp hb
  obtain ⟨tb, htb, rfl⟩ := exists_rowIdx S hbS
  obtain ⟨ta, hta, rfl⟩ := exists_rowIdx S (lt_trans hab hbS)
  rw [rowLen_at S htb, rowLen_at S hta]
  have hlt : tb < ta := by
    by_contra hc
    have := rowIdx_anti S (not_lt.mp hc)
    omega
  unfold rowIdx at hab ⊢
  have hsub : S.filter (fun x => ta < x) ⊆ S.filter (fun x => tb < x) := by
    intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hlt hz.2⟩
  have hcard := Finset.card_sdiff_of_subset hsub
  have hsd : (S.filter (fun x => tb < x)) \ (S.filter (fun x => ta < x)) ⊆ Finset.Ioc tb ta := by
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt, Finset.mem_Ioc] at hz ⊢
    exact ⟨hz.1.2, hz.2 hz.1.1⟩
  have h3 := Finset.card_le_card hsd
  rw [Fin.card_Ioc] at h3
  have h4 := Finset.card_le_card hsub
  have : tb.val < ta.val := hlt
  omega


/-! ### Effect of the two moves on rows -/

theorem card_filter_move {S : Finset (Fin m)} {u v : Fin m} (hu : u ∈ S) (hv : v ∉ S)
    (p : Fin m → Prop) [DecidablePred p] (hp : p u ↔ p v) :
    ((insert v (S.erase u)).filter p).card = (S.filter p).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_insert (by simp [hv]),
    ← Finset.add_sum_erase S _ hu]
  simp [hp]

theorem rowIdx_move1_other {S : Finset (Fin m)} {u v t : Fin m} (hu : u ∈ S) (hv : v ∉ S)
    (hvu : v.val = u.val + 1) (ht : t ∈ S.erase u) :
    rowIdx (insert v (S.erase u)) t = rowIdx S t := by
  unfold rowIdx
  apply card_filter_move hu hv
  have : t ≠ u := (Finset.mem_erase.mp ht).1
  have h2 : t.val ≠ u.val := fun h => this (Fin.ext h)
  simp only [Fin.lt_def]
  omega

theorem rowIdx_move1_new {S : Finset (Fin m)} {u v : Fin m} (hu : u ∈ S) (hv : v ∉ S)
    (hvu : v.val = u.val + 1) :
    rowIdx (insert v (S.erase u)) v = rowIdx S u := by
  unfold rowIdx
  rw [card_filter_move hu hv (fun x => v < x) (by constructor <;> intro h <;> simp only [Fin.lt_def] at h <;> omega)]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, by simp only [Fin.lt_def] at h ⊢; omega⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have hxv : x ≠ v := fun e => hv (e ▸ hx)
    have : x.val ≠ v.val := fun e => hxv (Fin.ext e)
    simp only [Fin.lt_def] at h ⊢
    omega

theorem rowLen_move1 {S : Finset (Fin m)} {u v : Fin m} (hu : u ∈ S) (hv : v ∉ S)
    (hvu : v.val = u.val + 1) :
    rowLen (insert v (S.erase u)) = Function.update (rowLen S) (rowIdx S u) (u.val + 2) := by
  funext a
  have hvT : v ∈ insert v (S.erase u) := Finset.mem_insert_self _ _
  by_cases ha : a = rowIdx S u
  · subst ha
    rw [Function.update_self]
    unfold rowLen
    have : (insert v (S.erase u)).filter
        (fun x => rowIdx (insert v (S.erase u)) x = rowIdx S u) = {v} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hx | ⟨hxu, hxS⟩, h⟩
        · exact hx
        · exfalso
          rw [rowIdx_move1_other hu hv hvu (Finset.mem_erase.mpr ⟨hxu, hxS⟩)] at h
          exact hxu (rowIdx_inj S hxS hu h)
      · rintro rfl
        exact ⟨Or.inl rfl, rowIdx_move1_new hu hv hvu⟩
    rw [this]; simp; omega
  · rw [Function.update_of_ne ha]
    unfold rowLen
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    by_cases hxv : x = v
    · subst hxv
      constructor
      · rintro ⟨_, h⟩
        rw [rowIdx_move1_new hu hv hvu] at h
        exact absurd h.symm ha
      · rintro ⟨h, _⟩; exact absurd h hv
    · by_cases hxu : x = u
      · constructor
        · rintro ⟨hh | ⟨h1, _⟩, _⟩
          · exact absurd hh hxv
          · exact absurd hxu h1
        · rintro ⟨_, h⟩
          rw [hxu] at h; exact absurd h.symm ha
      · constructor
        · rintro ⟨hx | ⟨_, hxS⟩, h⟩
          · exact absurd hx hxv
          · rw [rowIdx_move1_other hu hv hvu (Finset.mem_erase.mpr ⟨hxu, hxS⟩)] at h
            exact ⟨hxS, h⟩
        · rintro ⟨hxS, h⟩
          refine ⟨Or.inr ⟨hxu, hxS⟩, ?_⟩
          rw [rowIdx_move1_other hu hv hvu (Finset.mem_erase.mpr ⟨hxu, hxS⟩)]
          exact h

theorem rowIdx_move2_other {S : Finset (Fin m)} {z t : Fin m} (hz : z.val = 0) (hzS : z ∉ S)
    (ht : t ∈ S) : rowIdx (insert z S) t = rowIdx S t := by
  unfold rowIdx
  rw [Finset.filter_insert, if_neg]
  intro h
  rw [Fin.lt_def] at h
  omega

theorem rowIdx_move2_new {S : Finset (Fin m)} {z : Fin m} (hz : z.val = 0) (hzS : z ∉ S) :
    rowIdx (insert z S) z = S.card := by
  unfold rowIdx
  rw [Finset.filter_insert, if_neg (lt_irrefl z)]
  have : S.filter (fun x => z < x) = S := by
    apply Finset.filter_true_of_mem
    intro x hx
    have : x ≠ z := fun e => hzS (e ▸ hx)
    have h2 : x.val ≠ 0 := fun e => this (Fin.ext (by omega))
    rw [Fin.lt_def]; omega
  rw [this]

theorem rowLen_move2 {S : Finset (Fin m)} {z : Fin m} (hz : z.val = 0) (hzS : z ∉ S) :
    rowLen (insert z S) = Function.update (rowLen S) S.card 1 := by
  funext a
  by_cases ha : a = S.card
  · subst ha
    rw [Function.update_self]
    unfold rowLen
    have : (insert z S).filter (fun x => rowIdx (insert z S) x = S.card) = {z} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨hx | hxS, h⟩
        · exact hx
        · exfalso
          rw [rowIdx_move2_other hz hzS hxS] at h
          have := rowIdx_lt_card S hxS
          omega
      · rintro rfl
        exact ⟨Or.inl rfl, rowIdx_move2_new hz hzS⟩
    rw [this]; simp [hz]
  · rw [Function.update_of_ne ha]
    unfold rowLen
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases hxz : x = z
    · subst hxz
      constructor
      · rintro ⟨_, h⟩
        rw [rowIdx_move2_new hz hzS] at h
        exact absurd h.symm ha
      · rintro ⟨h, _⟩; exact absurd h hzS
    · constructor
      · rintro ⟨hx | hxS, h⟩
        · exact absurd hx hxz
        · rw [rowIdx_move2_other hz hzS hxS] at h; exact ⟨hxS, h⟩
      · rintro ⟨hxS, h⟩
        exact ⟨Or.inr hxS, by rw [rowIdx_move2_other hz hzS hxS]; exact h⟩

/-- adding one box to row `a` -/
theorem rows_update_succ (l : ℕ → ℕ) (a : ℕ) :
    Rows (Function.update l a (l a + 1)) = insert (a, a + l a) (Rows l) ∧
      (a, a + l a) ∉ Rows l := by
  constructor
  · ext ⟨c, d⟩
    show (c ≤ d ∧ d < c + Function.update l a (l a + 1) c) ↔
      ((c, d) = (a, a + l a) ∨ (c ≤ d ∧ d < c + l c))
    by_cases hc : c = a
    · subst hc
      rw [Function.update_self]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hd : d = c + l c
        · left; rw [hd]
        · right; exact ⟨h1, by omega⟩
      · rintro (h | ⟨h1, h2⟩)
        · have h' := Prod.mk.inj h
          exact ⟨by omega, by omega⟩
        · exact ⟨h1, by omega⟩
    · rw [Function.update_of_ne hc]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · exact absurd (Prod.mk.inj h).1 hc
        · exact h
  · intro h
    change a ≤ a + l a ∧ a + l a < a + l a at h
    omega


/-! ### Lemma 3.1 (b), (c): covers add exactly one box; bond 1 on the diagonal, 2 off it -/

theorem diag_move1 {S T : Finset (Fin m)} {u v : Fin m} (h : Move1 S T u v) :
    diag T = insert (rowIdx S u, rowIdx S u + (u.val + 1)) (diag S) ∧
      (rowIdx S u, rowIdx S u + (u.val + 1)) ∉ diag S := by
  obtain ⟨hu, hv, hvu, rfl⟩ := h
  have key := rows_update_succ (rowLen S) (rowIdx S u)
  have e : rowLen S (rowIdx S u) = u.val + 1 := rowLen_at S hu
  unfold diag
  rw [rowLen_move1 hu hv hvu]
  rw [e] at key
  have e2 : u.val + 2 = u.val + 1 + 1 := rfl
  rw [e2]
  exact key

theorem diag_move2 {S T : Finset (Fin m)} {z : Fin m} (h : Move2 S T z) :
    diag T = insert (S.card, S.card) (diag S) ∧ (S.card, S.card) ∉ diag S := by
  obtain ⟨hz, hzS, rfl⟩ := h
  have key := rows_update_succ (rowLen S) S.card
  rw [rowLen_zero S le_rfl] at key
  unfold diag
  rw [rowLen_move2 hz hzS]
  simpa using key

/-- **Lemma 3.1(b),(c).**  If `T = s_β S` is a Bruhat cover of orbit elements, then `D(T)` is `D(S)`
plus exactly one box `x`, and the bond `|⟨μ, β^∨⟩|` is `1` if `x` is a diagonal box and `2` otherwise. -/
theorem lemma31 {S T : Finset (Fin m)} {β : PRoot m}
    (hT : ofSet T = refl β (ofSet S)) (hell : ell (ofSet T) = ell (ofSet S) + 1) :
    ∃ x : ℕ × ℕ, x ∉ diag S ∧ diag T = insert x (diag S) ∧
      pair (ofSet S) β = if x.1 = x.2 then 1 else 2 := by
  rcases cov_witness hT hell with ⟨p, rfl, h1, hb⟩ | ⟨z, rfl, h2, hb⟩
  · obtain ⟨hd, hn⟩ := diag_move1 h1
    refine ⟨_, hn, hd, ?_⟩
    rw [hb]
    have : ¬ (rowIdx S p.1.2 = rowIdx S p.1.2 + (p.1.2.val + 1)) := by omega
    simp only [this, if_false]
  · obtain ⟨hd, hn⟩ := diag_move2 h2
    exact ⟨_, hn, hd, by rw [hb]; simp⟩

/-! ### Bruhat order = inclusion of shifted diagrams -/

/-- Bruhat order on `W/W_ω`: reflexive-transitive closure of covers. -/
def Bru (S T : Finset (Fin m)) : Prop := Relation.ReflTransGen Cov S T

theorem diag_subset_of_cov {S T : Finset (Fin m)} (h : Cov S T) : diag S ⊆ diag T := by
  obtain ⟨β, hT, hell⟩ := h
  obtain ⟨x, _, hd, _⟩ := lemma31 hT hell
  rw [hd]; exact Set.subset_insert _ _

theorem diag_subset_of_bru {S T : Finset (Fin m)} (h : Bru S T) : diag S ⊆ diag T := by
  induction h with
  | refl => exact subset_rfl
  | tail _ hc ih => exact ih.trans (diag_subset_of_cov hc)

theorem rows_mono {l l' : ℕ → ℕ} (h : ∀ a, l a ≤ l' a) : Rows l ⊆ Rows l' := by
  rintro ⟨c, d⟩ ⟨h1, h2⟩
  have := h c
  exact ⟨h1, by change d < c + l c at h2; change d < c + l' c; omega⟩

theorem rowLen_mono_of_diag {S T : Finset (Fin m)} (h : diag S ⊆ diag T) (a : ℕ) :
    rowLen S a ≤ rowLen T a := by
  by_cases h0 : rowLen S a = 0
  · omega
  · have hx : (a, a + rowLen S a - 1) ∈ diag S :=
      show a ≤ a + rowLen S a - 1 ∧ a + rowLen S a - 1 < a + rowLen S a by omega
    have := h hx
    have h2 : a + rowLen S a - 1 < a + rowLen T a := this.2
    omega

/-- **Add-box lemma.**  If `D(S) ⊊ D(T)`, some cover `S ⋖ U` has `D(U) ⊆ D(T)`. -/
theorem add_box {S T : Finset (Fin m)} (hsub : diag S ⊆ diag T) (hne : S ≠ T) :
    ∃ U, Cov S U ∧ diag U ⊆ diag T := by
  have hle := rowLen_mono_of_diag hsub
  have hex : ∃ a, rowLen S a < rowLen T a := by
    by_contra h
    apply hne
    apply rowLen_injective
    funext a
    exact le_antisymm (hle a) (not_lt.mp (fun hh => h ⟨a, hh⟩))
  obtain ⟨a, ha, hmin⟩ : ∃ a, rowLen S a < rowLen T a ∧ ∀ b < a, rowLen T b ≤ rowLen S b :=
    ⟨Nat.find hex, Nat.find_spec hex, fun b hb => not_lt.mp (Nat.find_min hex hb)⟩
  have hTstrict := rowLen_strict T
  have hTle := rowLen_le T a
  rcases Nat.eq_zero_or_pos (rowLen S a) with h0 | hpos
  · -- new row at the bottom: add the part 1
    have haS : S.card ≤ a := by
      by_contra hc
      have := (rowLen_pos_iff S a).mpr (not_le.mp hc); omega
    have haeq : a = S.card := by
      by_contra hc
      have hlt : S.card < a := lt_of_le_of_ne haS (Ne.symm hc)
      have h1 := hmin S.card hlt
      rw [rowLen_zero S le_rfl] at h1
      have := hTstrict S.card a hlt (by omega)
      omega
    have hm : 0 < m := by omega
    set z : Fin m := ⟨0, hm⟩ with hz
    have hzS : z ∉ S := by
      intro hzs
      have hlt := rowIdx_lt_card S hzs
      have e := rowLen_at S hzs
      have h1 := hmin (rowIdx S z) (by omega)
      have h2 := hle (rowIdx S z)
      have h3 := hTstrict (rowIdx S z) a (by omega) (by omega)
      have : z.val = 0 := rfl
      omega
    have hmv : Move2 S (insert z S) z := ⟨rfl, hzS, rfl⟩
    refine ⟨_, cov_of_move2 hmv, ?_⟩
    unfold diag
    rw [rowLen_move2 rfl hzS]
    apply rows_mono
    intro b
    by_cases hb : b = S.card
    · rw [hb, Function.update_self, ← haeq]; omega
    · rw [Function.update_of_ne hb]; exact hle b
  · -- extend row `a` by one box: replace the part `r = u+1` by `u+2`
    have haS : a < S.card := (rowLen_pos_iff S a).mp hpos
    obtain ⟨u, hu, rfl⟩ := exists_rowIdx S haS
    rw [rowLen_at S hu] at ha hpos
    have hum : u.val + 1 < m := by omega
    set v : Fin m := ⟨u.val + 1, hum⟩ with hv
    have hvu : v.val = u.val + 1 := rfl
    have hvS : v ∉ S := by
      intro hvs
      have hlt : rowIdx S v < rowIdx S u := rowIdx_lt S hvs (by rw [Fin.lt_def]; omega)
      have e := rowLen_at S hvs
      have h1 := hmin (rowIdx S v) hlt
      have h2 := hle (rowIdx S v)
      have h3 := hTstrict (rowIdx S v) (rowIdx S u) hlt (by omega)
      omega
    have hmv : Move1 S (insert v (S.erase u)) u v := ⟨hu, hvS, hvu, rfl⟩
    refine ⟨_, cov_of_move1 hmv, ?_⟩
    unfold diag
    rw [rowLen_move1 hu hvS hvu]
    apply rows_mono
    intro b
    by_cases hb : b = rowIdx S u
    · rw [hb, Function.update_self]; omega
    · rw [Function.update_of_ne hb]; exact hle b


theorem lemma31_abs {S T : Finset (Fin m)} {β : PRoot m}
    (hT : ofSet T = refl β (ofSet S)) (hell : ell (ofSet T) = ell (ofSet S) + 1) :
    ∃ x : ℕ × ℕ, x ∉ diag S ∧ diag T = insert x (diag S) ∧
      |pair (ofSet S) β| = if x.1 = x.2 then 1 else 2 := by
  obtain ⟨x, h1, h2, h3⟩ := lemma31 hT hell
  refine ⟨x, h1, h2, ?_⟩
  rw [h3]; split_ifs <;> norm_num

/-- measure: total row length -/
def tot (S : Finset (Fin m)) : ℕ := ∑ a ∈ Finset.range m, rowLen S a

theorem card_le_m (S : Finset (Fin m)) : S.card ≤ m := by
  simpa using Finset.card_le_univ S

theorem tot_mono {S T : Finset (Fin m)} (h : diag S ⊆ diag T) : tot S ≤ tot T :=
  Finset.sum_le_sum fun a _ => rowLen_mono_of_diag h a

theorem tot_update (l : ℕ → ℕ) {a : ℕ} (ha : a < m) (b : ℕ) :
    ∑ x ∈ Finset.range m, Function.update l a b x = b + ∑ x ∈ (Finset.range m).erase a, l x := by
  rw [Finset.sum_update_of_mem (Finset.mem_range.mpr ha) l b, Finset.sdiff_singleton_eq_erase]

theorem tot_cov {S T : Finset (Fin m)} (h : Cov S T) : tot T = tot S + 1 := by
  rcases cov_iff.mp h with ⟨u, v, hm⟩ | ⟨z, hm⟩
  · obtain ⟨hu, hv, hvu, rfl⟩ := hm
    have hlt : rowIdx S u < m := lt_of_lt_of_le (rowIdx_lt_card S hu) (card_le_m S)
    unfold tot
    rw [rowLen_move1 hu hv hvu, tot_update _ hlt,
      ← Finset.add_sum_erase _ (rowLen S) (Finset.mem_range.mpr hlt),
      rowLen_at S hu]
    omega
  · obtain ⟨hz, hzS, rfl⟩ := hm
    have hlt : S.card < m := by
      have : S.card < (Finset.univ : Finset (Fin m)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.subset_univ S) |>.mpr
          ⟨z, Finset.mem_univ _, hzS⟩)
      simpa using this
    unfold tot
    rw [rowLen_move2 hz hzS, tot_update _ hlt,
      ← Finset.add_sum_erase _ (rowLen S) (Finset.mem_range.mpr hlt),
      rowLen_zero S le_rfl]
    omega

/-- **Bruhat order on `W/W_ω` is inclusion of shifted diagrams** (Lemma 3.1, last sentence). -/
theorem bru_of_diag_subset {S T : Finset (Fin m)} (h : diag S ⊆ diag T) : Bru S T := by
  have key : ∀ n : ℕ, ∀ S : Finset (Fin m), tot T ≤ tot S + n → diag S ⊆ diag T → Bru S T := by
    intro n
    induction n with
    | zero =>
      intro S hM hS
      by_cases hST : S = T
      · subst hST; exact Relation.ReflTransGen.refl
      · obtain ⟨U, hU, hUT⟩ := add_box hS hST
        have := tot_mono hUT
        have := tot_cov hU
        omega
    | succ n ih =>
      intro S hM hS
      by_cases hST : S = T
      · subst hST; exact Relation.ReflTransGen.refl
      · obtain ⟨U, hU, hUT⟩ := add_box hS hST
        have := tot_cov hU
        exact Relation.ReflTransGen.head hU (ih U (by omega) hUT)
  exact key (tot T) S (Nat.le_add_left _ _) h

theorem bru_iff {S T : Finset (Fin m)} : Bru S T ↔ diag S ⊆ diag T :=
  ⟨diag_subset_of_bru, bru_of_diag_subset⟩

end DM3LG

open DM3LG in
#print axioms lemma31
open DM3LG in
#print axioms bru_iff
open DM3LG in
#print axioms add_box
