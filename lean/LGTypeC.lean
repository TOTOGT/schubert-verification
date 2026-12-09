import Mathlib

/-!
# LGTypeC — type C root data and the bond computation of Lemma 3.1 (Part 1: root data)

Scratch module (dm3-lab), not part of Dan Hawkley's repository.

LABELLING.  The manuscript uses `ε_1,…,ε_m` with simple roots `ε_i − ε_{i+1}`, `2ε_m`, and the
part attached to coordinate `i` is `m − i + 1`.  We re-index coordinates by `t = m − i ∈ Fin m`,
so coordinate `t` carries the part `t + 1`, and `i < k` becomes `u < t`.  Positive roots of `C_m`
in this labelling: `ε_t − ε_u`, `ε_t + ε_u` (`u < t`) and `2 ε_t`.  The list of positive roots is the
standard one for the stated simple roots; it is *stated*, not derived from a Lie algebra.

Everything else (coroots, the pairing `⟨μ, β^∨⟩`, reflections `s_β`, the inversion count) is
computed from the root vectors; no bond value is put in by hand.
-/

namespace DM3LG

variable {m : ℕ}

/-- weights, `ℚ^m` -/
abbrev Wt (m : ℕ) := Fin m → ℚ

def dot (x y : Wt m) : ℚ := ∑ i, x i * y i

def eps (t : Fin m) : Wt m := Pi.single t 1

theorem dot_add_right (x y z : Wt m) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_sub_right (x y z : Wt m) : dot x (y - z) = dot x y - dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

theorem dot_smul_right (x y : Wt m) (c : ℚ) : dot x (c • y) = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_left_comm]

theorem dot_eps_right (x : Wt m) (t : Fin m) : dot x (eps t) = x t := by
  simp [dot, eps, Pi.single_apply]

/-- positive roots of `C_m` (reversed labelling): `ε_t − ε_u`, `ε_t + ε_u` for `u < t`, and `2ε_t`. -/
abbrev PRoot (m : ℕ) :=
  {p : Fin m × Fin m // p.2 < p.1} ⊕ {p : Fin m × Fin m // p.2 < p.1} ⊕ Fin m

def rootVec : PRoot m → Wt m
  | .inl p => eps p.1.1 - eps p.1.2
  | .inr (.inl p) => eps p.1.1 + eps p.1.2
  | .inr (.inr t) => (2 : ℚ) • eps t

/-- coroot `β^∨ = 2β/(β,β)` -/
def coroot (β : PRoot m) : Wt m := (2 / dot (rootVec β) (rootVec β)) • rootVec β

/-- the pairing `⟨μ, β^∨⟩` -/
def pair (μ : Wt m) (β : PRoot m) : ℚ := dot μ (coroot β)

/-- the reflection `s_β μ = μ − ⟨μ, β^∨⟩ β` -/
def refl (β : PRoot m) (μ : Wt m) : Wt m := μ - pair μ β • rootVec β

theorem eps_apply (t i : Fin m) : eps t i = if i = t then 1 else 0 := by
  simp [eps, Pi.single_apply]

theorem dot_self_minus {t u : Fin m} (h : u < t) :
    dot (eps t - eps u) (eps t - eps u) = 2 := by
  rw [dot_sub_right, dot_eps_right, dot_eps_right]
  have : t ≠ u := ne_of_gt h
  simp [eps_apply, this, this.symm]; norm_num

theorem dot_self_plus {t u : Fin m} (h : u < t) :
    dot (eps t + eps u) (eps t + eps u) = 2 := by
  rw [dot_add_right, dot_eps_right, dot_eps_right]
  have : t ≠ u := ne_of_gt h
  simp [eps_apply, this, this.symm]; norm_num

theorem dot_self_long (t : Fin m) :
    dot ((2 : ℚ) • eps t) ((2 : ℚ) • eps t) = 4 := by
  rw [dot_smul_right, dot_eps_right]
  simp [eps_apply]; norm_num

/-- Short roots: coroot of `ε_t − ε_u` is itself; pairing is `μ_t − μ_u`. -/
theorem pair_minus (μ : Wt m) (p : {p : Fin m × Fin m // p.2 < p.1}) :
    pair μ (.inl p) = μ p.1.1 - μ p.1.2 := by
  unfold pair coroot rootVec
  simp only
  rw [dot_self_minus p.2, dot_smul_right, dot_sub_right, dot_eps_right, dot_eps_right]
  norm_num

theorem pair_plus (μ : Wt m) (p : {p : Fin m × Fin m // p.2 < p.1}) :
    pair μ (.inr (.inl p)) = μ p.1.1 + μ p.1.2 := by
  unfold pair coroot rootVec
  simp only
  rw [dot_self_plus p.2, dot_smul_right, dot_add_right, dot_eps_right, dot_eps_right]
  norm_num

/-- Long root `2ε_t`: coroot is `ε_t`, pairing is `μ_t`. -/
theorem pair_long (μ : Wt m) (t : Fin m) : pair μ (.inr (.inr t)) = μ t := by
  unfold pair coroot rootVec
  simp only
  rw [dot_self_long, dot_smul_right, dot_smul_right, dot_eps_right]
  norm_num; ring

theorem refl_minus (μ : Wt m) (p : {p : Fin m × Fin m // p.2 < p.1}) (i : Fin m) :
    refl (.inl p) μ i =
      if i = p.1.1 then μ p.1.2 else if i = p.1.2 then μ p.1.1 else μ i := by
  have hne : p.1.1 ≠ p.1.2 := ne_of_gt p.2
  unfold refl rootVec
  simp only [pair_minus, Pi.sub_apply, Pi.smul_apply, eps_apply, smul_eq_mul]
  by_cases h1 : i = p.1.1
  · simp [h1, hne]
  · by_cases h2 : i = p.1.2
    · simp [h2, hne.symm]
    · simp [h1, h2]

theorem refl_plus (μ : Wt m) (p : {p : Fin m × Fin m // p.2 < p.1}) (i : Fin m) :
    refl (.inr (.inl p)) μ i =
      if i = p.1.1 then -μ p.1.2 else if i = p.1.2 then -μ p.1.1 else μ i := by
  have hne : p.1.1 ≠ p.1.2 := ne_of_gt p.2
  unfold refl rootVec
  simp only [pair_plus, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, eps_apply, smul_eq_mul]
  by_cases h1 : i = p.1.1
  · simp [h1, hne]
  · by_cases h2 : i = p.1.2
    · simp [h2, hne.symm]
    · simp [h1, h2]

theorem refl_long (μ : Wt m) (t i : Fin m) :
    refl (.inr (.inr t)) μ i = if i = t then -μ t else μ i := by
  unfold refl rootVec
  simp only [pair_long, Pi.sub_apply, Pi.smul_apply, eps_apply, smul_eq_mul]
  by_cases h : i = t
  · subst h; simp; ring
  · simp [h]


/-! ### Orbit elements `ω`-orbit = sign vectors, the inversion count -/

/-- the sign vector with `−1` exactly on `S`; `ofSet ∅ = ω = ε_1+…+ε_m`. -/
def ofSet (S : Finset (Fin m)) : Wt m := fun t => if t ∈ S then -1 else 1

theorem ofSet_eq_iff {S T : Finset (Fin m)} : ofSet S = ofSet T ↔ S = T := by
  constructor
  · intro h
    ext t
    have := congrFun h t
    unfold ofSet at this
    by_cases h1 : t ∈ S <;> by_cases h2 : t ∈ T <;> simp [h1, h2] at this ⊢ <;> norm_num at this
  · rintro rfl; rfl

/-- number of positive roots `β` with `⟨μ, β^∨⟩ < 0`. -/
def ell (μ : Wt m) : ℕ := ∑ β : PRoot m, if pair μ β < 0 then 1 else 0

theorem sum_subtype_lt (f : Fin m × Fin m → ℕ) :
    ∑ p : {p : Fin m × Fin m // p.2 < p.1}, f p.1 =
      ∑ t : Fin m, ∑ u : Fin m, if u < t then f (t, u) else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) (by simp) f,
    Finset.sum_filter, Fintype.sum_prod_type]

theorem card_lt (t : Fin m) : ∑ u : Fin m, (if u < t then 1 else 0) = t.val := by
  rw [Finset.sum_boole]
  have : Finset.univ.filter (fun u : Fin m => u < t) = Finset.Iio t := by ext; simp
  rw [this]; simp

/-- **Lemma 3.1(a)** (inversion count): `#{β > 0 : ⟨μ,β^∨⟩ < 0} = ∑_{t ∈ S} (t+1)`, i.e. `|κ(μ)|`. -/
theorem ell_ofSet (S : Finset (Fin m)) : ell (ofSet S) = ∑ t ∈ S, (t.val + 1) := by
  unfold ell
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [pair_minus, pair_plus, pair_long]
  rw [sum_subtype_lt (fun q => if ofSet S q.1 - ofSet S q.2 < 0 then 1 else 0),
    sum_subtype_lt (fun q => if ofSet S q.1 + ofSet S q.2 < 0 then 1 else 0)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hR : ∑ t ∈ S, (t.val + 1) = ∑ t : Fin m, if t ∈ S then (t.val + 1) else 0 := by
    rw [Finset.sum_ite_mem]; simp
  rw [hR]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t ∈ S
  · have h1 : ∀ u : Fin m, ((if u < t then (if ofSet S t - ofSet S u < 0 then 1 else 0) else 0) +
        (if u < t then (if ofSet S t + ofSet S u < 0 then 1 else 0) else 0) : ℕ) =
        if u < t then 1 else 0 := by
      intro u
      by_cases hu : u < t <;> by_cases hs : u ∈ S <;> simp [ofSet, ht, hu, hs] <;> norm_num
    dsimp only
    rw [← add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun u _ => h1 u, card_lt]
    simp [ofSet, ht]
  · simp [ofSet, ht]
    refine ⟨fun i _ => ?_, fun i _ => ?_⟩ <;> by_cases hs : i ∈ S <;> simp [hs] <;> norm_num


theorem mem_iff_ofSet {S : Finset (Fin m)} {i : Fin m} : i ∈ S ↔ ofSet S i = -1 := by
  unfold ofSet; by_cases h : i ∈ S <;> simp [h]; norm_num

/-! ### The Weyl orbit of `ω` is the set of sign vectors -/

/-- orbit of `ω = ofSet ∅` under the reflections `s_β`, `β ∈ Φ⁺` -/
inductive InOrbit : Wt m → Prop
  | base : InOrbit (ofSet ∅)
  | step {μ : Wt m} (β : PRoot m) : InOrbit μ → InOrbit (refl β μ)

theorem refl_ofSet_sign (β : PRoot m) (S : Finset (Fin m)) :
    ∀ i, refl β (ofSet S) i = 1 ∨ refl β (ofSet S) i = -1 := by
  intro i
  have hs : ∀ j, ofSet S j = 1 ∨ ofSet S j = -1 := fun j => by
    unfold ofSet; by_cases h : j ∈ S <;> simp [h]
  rcases β with p | p | t
  · rw [refl_minus]; split_ifs <;> exact hs _
  · rw [refl_plus]; split_ifs
    · rcases hs p.1.2 with h | h <;> simp [h]
    · rcases hs p.1.1 with h | h <;> simp [h]
    · exact hs _
  · rw [refl_long]; split_ifs
    · rcases hs t with h | h <;> simp [h]
    · exact hs _

theorem sign_eq_ofSet {μ : Wt m} (h : ∀ i, μ i = 1 ∨ μ i = -1) :
    μ = ofSet (Finset.univ.filter (fun i => μ i = -1)) := by
  funext i
  unfold ofSet
  rcases h i with h1 | h1
  · simp [h1]
  · simp [h1]

theorem refl_ofSet_long_insert (S : Finset (Fin m)) (t : Fin m) (ht : t ∉ S) :
    refl (.inr (.inr t)) (ofSet S) = ofSet (insert t S) := by
  funext i
  rw [refl_long]
  unfold ofSet
  by_cases h : i = t
  · subst h; simp [ht]
  · simp [h]

/-- **Orbit theorem.** `W·ω = {sign vectors}` (as `W/W_ω`). -/
theorem inOrbit_iff (μ : Wt m) : InOrbit μ ↔ ∃ S, μ = ofSet S := by
  constructor
  · intro h
    induction h with
    | base => exact ⟨∅, rfl⟩
    | step β _ ih =>
      obtain ⟨S, rfl⟩ := ih
      exact ⟨_, sign_eq_ofSet (refl_ofSet_sign β S)⟩
  · rintro ⟨S, rfl⟩
    induction S using Finset.induction_on with
    | empty => exact InOrbit.base
    | insert t S ht ih =>
      rw [← refl_ofSet_long_insert S t ht]
      exact InOrbit.step _ ih

/-! ### Covers.  `ell` is the length function on `W/W_ω`. -/

/-- `T` covers `S` in the Bruhat order on `W/W_ω`: `T = s_β S` for a positive root `β` and the
length goes up by exactly one. -/
def Cov (S T : Finset (Fin m)) : Prop :=
  ∃ β : PRoot m, ofSet T = refl β (ofSet S) ∧ ell (ofSet T) = ell (ofSet S) + 1

/-- type 1 move: replace the part `u+1` by `u+2` (needs `u+2` absent). -/
def Move1 (S T : Finset (Fin m)) (u v : Fin m) : Prop :=
  u ∈ S ∧ v ∉ S ∧ v.val = u.val + 1 ∧ T = insert v (S.erase u)

/-- type 2 move: add the part `1`. -/
def Move2 (S T : Finset (Fin m)) (z : Fin m) : Prop :=
  z.val = 0 ∧ z ∉ S ∧ T = insert z S

theorem sum_move1 {S : Finset (Fin m)} {u v : Fin m} (hu : u ∈ S) (hv : v ∉ S) :
    ∑ x ∈ insert v (S.erase u), (x.val + 1) + (u.val + 1) =
      ∑ x ∈ S, (x.val + 1) + (v.val + 1) := by
  have h1 := Finset.add_sum_erase S (fun x : Fin m => x.val + 1) hu
  rw [Finset.sum_insert (by simp [hv])]
  omega

theorem cov_of_move1 {S T : Finset (Fin m)} {u v : Fin m} (h : Move1 S T u v) : Cov S T := by
  obtain ⟨hu, hv, hvu, rfl⟩ := h
  have hlt : u < v := by rw [Fin.lt_def]; omega
  refine ⟨.inl ⟨(v, u), hlt⟩, ?_, ?_⟩
  · funext i
    rw [refl_minus]
    have huv : v ≠ u := ne_of_gt hlt
    by_cases h1 : i = v
    · subst h1; simp [ofSet, hu]
    · by_cases h2 : i = u
      · subst h2; simp [ofSet, hv, h1]
      · simp [ofSet, h1, h2]
  · rw [ell_ofSet, ell_ofSet]
    have := sum_move1 hu hv
    omega

theorem cov_of_move2 {S T : Finset (Fin m)} {z : Fin m} (h : Move2 S T z) : Cov S T := by
  obtain ⟨hz, hzS, rfl⟩ := h
  refine ⟨.inr (.inr z), (refl_ofSet_long_insert S z hzS).symm, ?_⟩
  rw [ell_ofSet, ell_ofSet, Finset.sum_insert hzS]
  omega


/-- membership in the reflected set, for a `ε_t − ε_u` move -/
theorem mem_refl_minus {S T : Finset (Fin m)} {p : {p : Fin m × Fin m // p.2 < p.1}}
    (hT : ofSet T = refl (.inl p) (ofSet S)) (i : Fin m) :
    i ∈ T ↔ (if i = p.1.1 then p.1.2 ∈ S else if i = p.1.2 then p.1.1 ∈ S else i ∈ S) := by
  rw [mem_iff_ofSet, hT, refl_minus]
  split_ifs <;> exact mem_iff_ofSet.symm

theorem mem_refl_plus {S T : Finset (Fin m)} {p : {p : Fin m × Fin m // p.2 < p.1}}
    (hT : ofSet T = refl (.inr (.inl p)) (ofSet S)) (i : Fin m) :
    i ∈ T ↔ (if i = p.1.1 then p.1.2 ∉ S else if i = p.1.2 then p.1.1 ∉ S else i ∈ S) := by
  rw [mem_iff_ofSet, hT, refl_plus]
  have hs : ∀ j, ofSet S j = 1 ∨ ofSet S j = -1 := fun j => by
    unfold ofSet; by_cases h : j ∈ S <;> simp [h]
  have key : ∀ j, (-(ofSet S j) = -1 ↔ j ∉ S) := fun j => by
    unfold ofSet; by_cases h : j ∈ S <;> simp [h]; norm_num
  split_ifs
  · exact key _
  · exact key _
  · exact mem_iff_ofSet.symm

theorem mem_refl_long {S T : Finset (Fin m)} {t : Fin m}
    (hT : ofSet T = refl (.inr (.inr t)) (ofSet S)) (i : Fin m) :
    i ∈ T ↔ (if i = t then t ∉ S else i ∈ S) := by
  rw [mem_iff_ofSet, hT, refl_long]
  have key : (-(ofSet S t) = -1 ↔ t ∉ S) := by
    unfold ofSet; by_cases h : t ∈ S <;> simp [h]; norm_num
  split_ifs with h
  · subst h; exact key
  · exact mem_iff_ofSet.symm

theorem cov_minus {S T : Finset (Fin m)} {p : {p : Fin m × Fin m // p.2 < p.1}}
    (hT : ofSet T = refl (.inl p) (ofSet S)) (hell : ell (ofSet T) = ell (ofSet S) + 1) :
    Move1 S T p.1.2 p.1.1 := by
  obtain ⟨⟨t, u⟩, hlt⟩ := p
  have hne : t ≠ u := ne_of_gt hlt
  have hmem := mem_refl_minus hT
  simp only at hmem
  rw [ell_ofSet, ell_ofSet] at hell
  by_cases ht : t ∈ S <;> by_cases hu : u ∈ S
  · -- both in S: T = S
    exfalso
    have : T = S := by
      ext i; rw [hmem i]
      by_cases h1 : i = t
      · subst h1; simp [hu, ht]
      · by_cases h2 : i = u
        · subst h2; simp [ht, hu]
        · simp [h1, h2]
    subst this; omega
  · -- t ∈ S, u ∉ S: T = insert u (S.erase t)
    exfalso
    have hT' : T = insert u (S.erase t) := by
      ext i; rw [hmem i]
      by_cases h1 : i = t
      · subst h1; simp [hu, hne]
      · by_cases h2 : i = u
        · subst h2; simp [ht, h1]
        · simp [h1, h2]
    have h1 := Finset.add_sum_erase S (fun x : Fin m => x.val + 1) ht
    rw [hT', Finset.sum_insert (by simp [hu])] at hell
    have : u < t := hlt
    rw [Fin.lt_def] at this
    omega
  · -- t ∉ S, u ∈ S: the genuine move
    refine ⟨hu, ht, ?_, ?_⟩
    · show t.val = u.val + 1
      have hT' : T = insert t (S.erase u) := by
        ext i; rw [hmem i]
        by_cases h1 : i = t
        · subst h1; simp [hu]
        · by_cases h2 : i = u
          · subst h2; simp [ht, h1, hne.symm]
          · simp [h1, h2]
      have h1 := Finset.add_sum_erase S (fun x : Fin m => x.val + 1) hu
      rw [hT', Finset.sum_insert (by simp [ht])] at hell
      have : u < t := hlt
      rw [Fin.lt_def] at this
      omega
    · ext i; rw [hmem i]
      by_cases h1 : i = t
      · subst h1; simp [hu]
      · by_cases h2 : i = u
        · subst h2; simp [ht, h1, hne.symm]
        · simp [h1, h2]
  · -- neither
    exfalso
    have : T = S := by
      ext i; rw [hmem i]
      by_cases h1 : i = t
      · subst h1; simp [hu, ht]
      · by_cases h2 : i = u
        · subst h2; simp [ht, hu]
        · simp [h1, h2]
    subst this; omega


theorem cov_plus {S T : Finset (Fin m)} {p : {p : Fin m × Fin m // p.2 < p.1}}
    (hT : ofSet T = refl (.inr (.inl p)) (ofSet S)) (hell : ell (ofSet T) = ell (ofSet S) + 1) :
    False := by
  obtain ⟨⟨t, u⟩, hlt⟩ := p
  have hne : t ≠ u := ne_of_gt hlt
  have hmem := mem_refl_plus hT
  simp only at hmem
  rw [ell_ofSet, ell_ofSet] at hell
  have hlt' : u.val < t.val := hlt
  by_cases ht : t ∈ S <;> by_cases hu : u ∈ S
  · -- both in S : T = (S.erase t).erase u
    have hT' : T = (S.erase t).erase u := by
      ext i; rw [hmem i]
      by_cases h1 : i = t
      · subst h1; simp [hu, hne, ht]
      · by_cases h2 : i = u
        · subst h2; simp [ht, h1]
        · simp [h1, h2]
    have h1 := Finset.add_sum_erase S (fun x : Fin m => x.val + 1) ht
    have h2 := Finset.add_sum_erase (S.erase t) (fun x : Fin m => x.val + 1)
      (Finset.mem_erase.mpr ⟨hne.symm, hu⟩)
    rw [hT'] at hell
    omega
  · have hT' : T = S := by
      ext i; rw [hmem i]
      by_cases h1 : i = t
      · subst h1; simp [hu, ht]
      · by_cases h2 : i = u
        · subst h2; simp [ht, hu, h1]
        · simp [h1, h2]
    subst hT'; omega
  · have hT' : T = S := by
      ext i; rw [hmem i]
      by_cases h1 : i = t
      · subst h1; simp [hu, ht]
      · by_cases h2 : i = u
        · subst h2; simp [ht, hu, h1]
        · simp [h1, h2]
    subst hT'; omega
  · -- neither: T = insert t (insert u S)
    have hT' : T = insert t (insert u S) := by
      ext i; rw [hmem i]
      by_cases h1 : i = t
      · subst h1; simp [hu, ht]
      · by_cases h2 : i = u
        · subst h2; simp [ht, h1, hu]
        · simp [h1, h2]
    rw [hT', Finset.sum_insert (by simp [ht, hne]), Finset.sum_insert hu] at hell
    omega

theorem cov_long {S T : Finset (Fin m)} {t : Fin m}
    (hT : ofSet T = refl (.inr (.inr t)) (ofSet S)) (hell : ell (ofSet T) = ell (ofSet S) + 1) :
    Move2 S T t := by
  have hmem := mem_refl_long hT
  rw [ell_ofSet, ell_ofSet] at hell
  by_cases ht : t ∈ S
  · exfalso
    have hT' : T = S.erase t := by
      ext i; rw [hmem i]
      by_cases h1 : i = t
      · subst h1; simp [ht]
      · simp [h1]
    have h1 := Finset.add_sum_erase S (fun x : Fin m => x.val + 1) ht
    rw [hT'] at hell
    omega
  · have hT' : T = insert t S := by
      ext i; rw [hmem i]
      by_cases h1 : i = t
      · subst h1; simp [ht]
      · simp [h1]
    rw [hT', Finset.sum_insert ht] at hell
    exact ⟨by omega, ht, hT'⟩

/-- **Classification of Bruhat covers on `W/W_ω`** (Lemma 3.1(b), group-theoretic form):
the covers are exactly the two move families. -/
theorem cov_iff {S T : Finset (Fin m)} :
    Cov S T ↔ (∃ u v, Move1 S T u v) ∨ (∃ z, Move2 S T z) := by
  constructor
  · rintro ⟨β, hT, hell⟩
    rcases β with p | p | t
    · exact Or.inl ⟨_, _, cov_minus hT hell⟩
    · exact (cov_plus hT hell).elim
    · exact Or.inr ⟨_, cov_long hT hell⟩
  · rintro (⟨u, v, h⟩ | ⟨z, h⟩)
    · exact cov_of_move1 h
    · exact cov_of_move2 h

/-- Bond of the cover `S → T` through the root `β`: `|⟨μ, β^∨⟩|`. -/
theorem bond_move1 {S T : Finset (Fin m)} {u v : Fin m} (h : Move1 S T u v)
    (hlt : u < v) : |pair (ofSet S) (.inl ⟨(v, u), hlt⟩)| = 2 := by
  obtain ⟨hu, hv, _, _⟩ := h
  rw [pair_minus]; simp [ofSet, hu, hv]; norm_num

theorem bond_move2 {S T : Finset (Fin m)} {z : Fin m} (h : Move2 S T z) :
    |pair (ofSet S) (.inr (.inr z))| = 1 := by
  obtain ⟨_, hz, _⟩ := h
  rw [pair_long]; simp [ofSet, hz]


/-- **Bond of a cover, any witnessing root.**  If `T = s_β S` is a cover, then either `β = ε_v − ε_u`
and `T = S − {u} + {v}` (`v = u+1`), with `|⟨μ,β^∨⟩| = 2`; or `β = 2ε_z` and `T = S + {z}`
(`z = 0`), with `|⟨μ,β^∨⟩| = 1`. -/
theorem cov_witness {S T : Finset (Fin m)} {β : PRoot m}
    (hT : ofSet T = refl β (ofSet S)) (hell : ell (ofSet T) = ell (ofSet S) + 1) :
    (∃ p : {p : Fin m × Fin m // p.2 < p.1}, β = .inl p ∧ Move1 S T p.1.2 p.1.1 ∧
        pair (ofSet S) β = 2) ∨
    (∃ z, β = .inr (.inr z) ∧ Move2 S T z ∧ pair (ofSet S) β = 1) := by
  rcases β with p | p | t
  · left
    have h := cov_minus hT hell
    refine ⟨p, rfl, h, ?_⟩
    obtain ⟨hu, hv, _, _⟩ := h
    rw [pair_minus]; simp [ofSet, hu, hv]; norm_num
  · exact (cov_plus hT hell).elim
  · right
    have h := cov_long hT hell
    refine ⟨t, rfl, h, ?_⟩
    obtain ⟨_, hz, _⟩ := h
    rw [pair_long]; simp [ofSet, hz]

theorem dot_smul_left (c : ℚ) (x y : Wt m) : dot (c • x) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

/-- the pairing is linear in the weight: `⟨jμ, β^∨⟩ = j ⟨μ, β^∨⟩` -/
theorem pair_smul (c : ℚ) (μ : Wt m) (β : PRoot m) : pair (c • μ) β = c * pair μ β := by
  unfold pair; rw [dot_smul_left]

end DM3LG
