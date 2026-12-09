import Mathlib
import LGWeight

/-!
# LGEndpoint — the explicit weight equals the rational LS endpoint weight

For the manuscript's LS paths `IndPath j S0` (cuts `(a_i, τ_i)`, rational `a_i`), the endpoint of the
path (Littelmann) is `π(1) = Σ_i (a_i - a_{i-1}) · j · τ_i(ω)`, with `τ(ω)_i = -1` iff `rev i ∈ τ`
(sign-vector convention of `signOfSet`) and `a_0 = 0`.  We prove that, through `indEquivMono`, it equals
`wtMap`.  Integrality is then immediate (`wtMap` is `ℤ`-valued), and the half-integrality of the
rational formula is a corollary.
-/
namespace DM3LG
open RankOne

variable {m : ℕ} {j : ℕ} {S0 : Finset (Fin m)}

/-- previous cut parameter (0 for the first cut) -/
noncomputable def prevA (C : Finset (ℚ × Finset (Fin m))) (a : ℚ) : ℚ :=
  ((insert (0 : ℚ) ((C.filter (fun q => q.1 < a)).image Prod.fst))).max' (Finset.insert_nonempty _ _)

/-- rational LS endpoint weight `Σ (a_i - a_{i-1}) j τ_i(ω)` -/
noncomputable def endpt (I : IndPath j S0) (i : Fin m) : ℚ :=
  ∑ p ∈ I.cuts, (p.1 - prevA I.cuts p.1) * j * (if Fin.rev i ∈ p.2 then (-1 : ℚ) else 1)

theorem Sτ_lsOf {S : Finset (Fin m)} (hS : diag S ⊆ diag S0) : Sτ S0 (lsOf S0 S) = S := by
  obtain ⟨h1, h2⟩ := Sτ_spec (S0 := S0) (lsOf S0 S)
  exact (lsOf_injective hS h1 h2).symm

open Classical in
theorem prevLvl_image (hj : 1 ≤ j) (I : IndPath j S0) {p : ℚ × Finset (Fin m)} (hp : p ∈ I.cuts) :
    ((prevLvl (I.cuts.image (fun q => (vOf j q.1, lsOf S0 q.2))) (vOf j p.1) : ℕ) : ℚ)
      = 2 * j * prevA I.cuts p.1 := by
  set φ : ℚ × Finset (Fin m) → ℕ × LowerSet (P0 S0) := fun q => (vOf j q.1, lsOf S0 q.2) with hφ
  by_cases h : (I.cuts.filter (fun q => q.1 < p.1)).Nonempty
  · obtain ⟨qs, hqsF, hmaxF⟩ := Finset.exists_max_image _ (fun q : ℚ × Finset (Fin m) => q.1) h
    have hqs : qs ∈ I.cuts ∧ qs.1 < p.1 := Finset.mem_filter.mp hqsF
    have hmax : ∀ q ∈ I.cuts, q.1 < p.1 → q.1 ≤ qs.1 := fun q hq hqp =>
      hmaxF q (Finset.mem_filter.mpr ⟨hq, hqp⟩)
    have hA : prevA I.cuts p.1 = qs.1 := by
      unfold prevA
      apply le_antisymm
      · apply Finset.max'_le
        intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact (I.range_ok qs hqs.1).1.le
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
          rw [Finset.mem_filter] at hq
          exact hmax q hq.1 hq.2
      · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨qs, hqsF, rfl⟩))
    have hnat : prevLvl (I.cuts.image φ) (vOf j p.1) = vOf j qs.1 := by
      apply le_antisymm
      · unfold prevLvl
        apply Finset.sup_le
        intro b hb
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
        rw [Finset.mem_filter] at hc
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc.1
        have hlt : vOf j q.1 < vOf j p.1 := hc.2
        have hqp := (I.vOf_lt_iff hj hq hp).mp hlt
        have := hmax q hq hqp
        rcases this.eq_or_lt with e | e
        · show vOf j q.1 ≤ vOf j qs.1
          rw [e]
        · exact ((I.vOf_lt_iff hj hq hqs.1).mpr e).le
      · exact le_prevLvl (a := vOf j p.1) (q := φ qs) (Finset.mem_image.mpr ⟨qs, hqs.1, rfl⟩)
          ((I.vOf_lt_iff hj hqs.1 hp).mpr hqs.2)
    rw [hnat, hA, I.cast_vOf hqs.1 hj]
  · have hA : prevA I.cuts p.1 = 0 := by
      unfold prevA
      apply le_antisymm
      · apply Finset.max'_le
        intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact le_rfl
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
          exact absurd ⟨q, hq⟩ h
      · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have hnat : prevLvl (I.cuts.image φ) (vOf j p.1) = 0 := by
      apply Nat.eq_zero_of_le_zero
      unfold prevLvl
      apply Finset.sup_le
      intro b hb
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
      rw [Finset.mem_filter] at hc
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc.1
      exact absurd ⟨q, Finset.mem_filter.mpr ⟨hq, (I.vOf_lt_iff hj hq hp).mp hc.2⟩⟩ h
    rw [hnat, hA]; simp

open Classical in
/-- **The explicit level-set weight equals the rational LS endpoint weight.** -/
theorem wtMap_eq_endpt (hj : 1 ≤ j) (I : IndPath j S0) (i : Fin m) :
    ((wtMap (indEquivMono hj I) i : ℤ) : ℚ) = endpt I i := by
  set φ : ℚ × Finset (Fin m) → ℕ × LowerSet (P0 S0) := fun q => (vOf j q.1, lsOf S0 q.2) with hφ
  have hinj : Set.InjOn φ (I.cuts : Set (ℚ × Finset (Fin m))) := by
    intro p hp q hq h
    have h1 : vOf j p.1 = vOf j q.1 := congrArg Prod.fst h
    exact I.inj p hp q hq ((I.vOf_eq_iff hj hp hq).mp h1)
  have hmain : wtMap (indEquivMono hj I) i = wtLS (I.toLS hj) i :=
    wtMap_eq_wtLS hj (I.toLS hj) i
  have hcuts : (I.toLS hj).cuts = I.cuts.image φ := rfl
  -- total gap = 2j
  have htot : ∑ p ∈ I.cuts, (vOf j p.1 - prevLvl (I.cuts.image φ) (vOf j p.1)) = 2 * j := by
    have := tele_sum (I.cuts.image φ) (2 * j) ?_ (I.toLS hj).range_ok (I.toLS hj).terminal
      (fun _ => 1) (fun _ => 1) (by intro v hv p hp _ _; rfl)
    · rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)] at this
      simpa using this.symm
    · exact (I.toLS hj).inj
  -- per-cut gap in ℚ
  have hgap : ∀ p ∈ I.cuts,
      (((vOf j p.1 - prevLvl (I.cuts.image φ) (vOf j p.1) : ℕ) : ℤ) : ℚ)
        = 2 * j * (p.1 - prevA I.cuts p.1) := by
    intro p hp
    have hle : prevLvl (I.cuts.image φ) (vOf j p.1) ≤ vOf j p.1 := by
      have hpos : 0 < vOf j p.1 := by
        have h1 := I.cast_vOf hp hj
        have h0 := (I.range_ok p hp).1
        have hjq : (0 : ℚ) < j := by exact_mod_cast hj
        have : (0 : ℚ) < ((vOf j p.1 : ℕ) : ℚ) := by rw [h1]; positivity
        exact_mod_cast this
      exact (prevLvl_lt hpos (fun q _ h => h)).le
    push_cast [Nat.cast_sub hle]
    rw [prevLvl_image hj I hp, I.cast_vOf hp hj]; ring
  have hsum1 : ∑ p ∈ I.cuts, (p.1 - prevA I.cuts p.1) = 1 := by
    have h2 : ∑ p ∈ I.cuts, (((vOf j p.1 - prevLvl (I.cuts.image φ) (vOf j p.1) : ℕ) : ℤ) : ℚ)
        = 2 * j := by
      have := congrArg (fun n : ℕ => ((n : ℤ) : ℚ)) htot
      simpa [Nat.cast_sum] using this
    rw [Finset.sum_congr rfl hgap, ← Finset.mul_sum] at h2
    have hjq : (0 : ℚ) < 2 * j := by
      have : (0 : ℚ) < j := by exact_mod_cast hj
      positivity
    exact (mul_right_inj' hjq.ne').mp (by rw [h2]; ring)
  rw [hmain]
  unfold wtLS endpt
  rw [hcuts]
  push_cast
  rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
  have hterm : ∀ p ∈ I.cuts,
      (((vOf j p.1 - prevLvl (I.cuts.image φ) (vOf j p.1) : ℕ) : ℚ) *
        (if Fin.rev i ∈ Sτ S0 (lsOf S0 p.2) then (1 : ℚ) else 0))
      = 2 * j * ((p.1 - prevA I.cuts p.1)) * (if Fin.rev i ∈ p.2 then (1 : ℚ) else 0) := by
    intro p hp
    rw [Sτ_lsOf (I.diag_le p hp)]
    have := hgap p hp
    simp only [Int.cast_natCast] at this
    rw [this]
  have hsum_ite : ∀ p ∈ I.cuts,
      (p.1 - prevA I.cuts p.1) * j * (if Fin.rev i ∈ p.2 then (-1 : ℚ) else 1)
      = (p.1 - prevA I.cuts p.1) * j
        - 2 * j * (p.1 - prevA I.cuts p.1) * (if Fin.rev i ∈ p.2 then (1 : ℚ) else 0) := by
    intro p _; split_ifs <;> ring
  have hA : ∑ p ∈ I.cuts, (((vOf j p.1 - prevLvl (I.cuts.image φ) (vOf j p.1) : ℕ) : ℚ) *
        (if Fin.rev i ∈ Sτ S0 (lsOf S0 p.2) then (1 : ℚ) else 0))
      = ∑ p ∈ I.cuts, 2 * j * ((p.1 - prevA I.cuts p.1)) * (if Fin.rev i ∈ p.2 then (1 : ℚ) else 0) :=
    Finset.sum_congr rfl hterm
  have e1 : ∑ p ∈ I.cuts, (p.1 - prevA I.cuts p.1) * j = j := by
    rw [← Finset.sum_mul, hsum1]; ring
  rw [Finset.sum_congr rfl hsum_ite, Finset.sum_sub_distrib, e1, hA]

end DM3LG

open DM3LG in
#print axioms wtMap_eq_endpt
