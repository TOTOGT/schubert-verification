import Mathlib

/-!
# LGTele — bookkeeping lemma: sum over levels = sum over cuts weighted by gaps

Pure finite combinatorics.  `C` is a finite set of cuts `(v, x)` with distinct levels in `[1,n]` and
a terminal cut at `n`; `h v` is the datum attached to the first cut at or above level `v`.
-/
namespace DM3LG

/-- the level of the previous cut (0 if none). -/
def prevLvl {X : Type*} (C : Finset (ℕ × X)) (a : ℕ) : ℕ :=
  ((C.filter (fun q => q.1 < a)).image Prod.fst).sup id

theorem prevLvl_lt {X : Type*} {C : Finset (ℕ × X)} {a v : ℕ} (hv : 0 < v)
    (h : ∀ q ∈ C, v ≤ q.1 → a ≤ q.1) : prevLvl C a < v := by
  unfold prevLvl
  rw [Finset.sup_lt_iff hv]
  intro b hb
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  rw [Finset.mem_filter] at hq
  by_contra hcon
  have := h q hq.1 (by simpa using hcon)
  have := hq.2; omega

theorem le_prevLvl {X : Type*} {C : Finset (ℕ × X)} {a : ℕ} {q : ℕ × X} (hq : q ∈ C)
    (h : q.1 < a) : q.1 ≤ prevLvl C a := by
  unfold prevLvl
  exact Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩, rfl⟩)

theorem tele_sum {X : Type*} (C : Finset (ℕ × X)) (n : ℕ)
    (hinj : ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q)
    (hrange : ∀ p ∈ C, 1 ≤ p.1 ∧ p.1 ≤ n) (hterm : ∃ p ∈ C, p.1 = n)
    (f : X → ℕ) (h : ℕ → ℕ)
    (hh : ∀ v ∈ Finset.Icc 1 n, ∀ p ∈ C, v ≤ p.1 → (∀ q ∈ C, v ≤ q.1 → p.1 ≤ q.1) → h v = f p.2) :
    ∑ v ∈ Finset.Icc 1 n, h v = ∑ p ∈ C, (p.1 - prevLvl C p.1) * f p.2 := by
  -- the first cut at or above each level
  have hex : ∀ v ∈ Finset.Icc 1 n, ∃ p ∈ C, v ≤ p.1 ∧ ∀ q ∈ C, v ≤ q.1 → p.1 ≤ q.1 := by
    intro v hv
    obtain ⟨t, ht, ht1⟩ := hterm
    have hne : (C.filter (fun r => v ≤ r.1)).Nonempty :=
      ⟨t, Finset.mem_filter.mpr ⟨ht, by rw [ht1]; exact (Finset.mem_Icc.mp hv).2⟩⟩
    obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image _ (fun r : ℕ × X => r.1) hne
    rw [Finset.mem_filter] at hq
    exact ⟨q, hq.1, hq.2, fun r hr hvr => hmin r (Finset.mem_filter.mpr ⟨hr, hvr⟩)⟩
  -- membership of `v` in the gap of `p` iff `p` is the first cut at or above `v`
  have key : ∀ v ∈ Finset.Icc 1 n, ∀ p ∈ C,
      (v ∈ Finset.Ioc (prevLvl C p.1) p.1) ↔ (v ≤ p.1 ∧ ∀ q ∈ C, v ≤ q.1 → p.1 ≤ q.1) := by
    intro v hv p hp
    have hv0 : 0 < v := (Finset.mem_Icc.mp hv).1
    rw [Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, fun q hq hvq => ?_⟩
      by_contra hcon
      have := le_prevLvl hq (not_le.mp hcon)
      omega
    · rintro ⟨h2, h3⟩
      exact ⟨prevLvl_lt hv0 h3, h2⟩
  calc ∑ v ∈ Finset.Icc 1 n, h v
      = ∑ v ∈ Finset.Icc 1 n, ∑ p ∈ C, if v ∈ Finset.Ioc (prevLvl C p.1) p.1 then h v else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        obtain ⟨p0, hp0, h1, h2⟩ := hex v hv
        rw [Finset.sum_eq_single p0]
        · rw [if_pos ((key v hv p0 hp0).mpr ⟨h1, h2⟩)]
        · intro p hp hne
          rw [if_neg]
          intro hmem
          obtain ⟨h1', h2'⟩ := (key v hv p hp).mp hmem
          exact hne (hinj p hp p0 hp0 (le_antisymm (h2' p0 hp0 h1) (h2 p hp h1')))
        · intro hn; exact absurd hp0 hn
    _ = ∑ p ∈ C, ∑ v ∈ Finset.Icc 1 n, if v ∈ Finset.Ioc (prevLvl C p.1) p.1 then h v else 0 :=
        Finset.sum_comm
    _ = ∑ p ∈ C, (p.1 - prevLvl C p.1) * f p.2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hsub : Finset.Ioc (prevLvl C p.1) p.1 ⊆ Finset.Icc 1 n := by
          intro v hv
          have := (Finset.mem_Ioc.mp hv)
          have := hrange p hp
          rw [Finset.mem_Icc]; omega
        rw [← Finset.sum_filter, show (Finset.Icc 1 n).filter (fun v => v ∈ Finset.Ioc (prevLvl C p.1) p.1)
          = Finset.Ioc (prevLvl C p.1) p.1 from by
            ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩]
        rw [Finset.sum_congr rfl (g := fun _ => f p.2)]
        · simp
        · intro v hv
          have hv' := hsub hv
          exact hh v hv' p hp ((key v hv' p hp).mp hv).1 ((key v hv' p hp).mp hv).2

end DM3LG

open DM3LG in
#print axioms tele_sum
