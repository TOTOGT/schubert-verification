import Mathlib
import LGShapes
import LGUnitString

/-!
# LGChain — the concrete admissible-chain model and Littelmann's Lemma 3 at short nodes

A *chain* of length `N` over the shape `κ` is a sequence of shapes `p 0, …, p (N-1)` (finite sets of positive
parts) with `p 0 ⊂ κ`, `p (v+1) ⊂ p v` (shifted-diagram containment `Cont`) and `#p (2u) = #p (2u+1)`
(the diagonal parity condition).  For a short node `q` (swapping the parts `q`, `q+1`), the unit walk is
`unitsS q p v = [q ∈ p v] - [q+1 ∈ p v]`; the concrete lowering operator flips the shape at the last-minimum
index of this walk.  We prove it preserves chains (Lemma 3, short case), matches `fW`, and likewise for raising.
-/
namespace DM3LG
open Finset

lemma cont_trans {a b c : Finset ℕ} (h1 : Cont a b) (h2 : Cont b c) : Cont a c := fun t => le_trans (h1 t) (h2 t)

/-- admissible chains over `κ` of length `N` -/
def Adm (κ : Finset ℕ) (N : ℕ) (p : ℕ → Finset ℕ) : Prop :=
  (∀ v, v < N → ∀ x ∈ p v, 1 ≤ x) ∧ (0 < N → Cont (p 0) κ) ∧ (∀ v, v + 1 < N → Cont (p (v + 1)) (p v)) ∧
    (∀ u, 2 * u + 1 < N → (p (2 * u)).card = (p (2 * u + 1)).card)

/-- the predecessor of position `w` (the base shape `κ` for `w = 0`) -/
def prv (κ : Finset ℕ) (p : ℕ → Finset ℕ) (w : ℕ) : Finset ℕ := if w = 0 then κ else p (w - 1)

/-- single-index update of an admissible chain -/
lemma adm_update1 {κ : Finset ℕ} {N : ℕ} {p : ℕ → Finset ℕ} (hA : Adm κ N p) {w : ℕ} (hw : w < N)
    {σ : Finset ℕ} (hpos : ∀ x ∈ σ, 1 ≤ x) (h1 : Cont σ (prv κ p w))
    (h2 : w + 1 < N → Cont (p (w + 1)) σ) (h3 : σ.card = (p w).card) :
    Adm κ N (Function.update p w σ) := by
  obtain ⟨hP, hC0, hC, hK⟩ := hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv x hx
    by_cases h : v = w
    · subst h; simp at hx; exact hpos x hx
    · rw [Function.update_of_ne h] at hx; exact hP v hv x hx
  · intro hN
    by_cases h : w = 0
    · subst h; simp; simpa [prv] using h1
    · rw [Function.update_of_ne (Ne.symm h)]; exact hC0 hN
  · intro v hv
    by_cases hvw : v + 1 = w
    · have hne : v ≠ w := by omega
      have e1 : Function.update p w σ (v + 1) = σ := by rw [hvw, Function.update_self]
      have e2 : Function.update p w σ v = p v := Function.update_of_ne hne _ _
      have e3 : prv κ p w = p v := by unfold prv; rw [if_neg (by omega)]; congr 1; omega
      rw [e1, e2, ← e3]; exact h1
    · by_cases hv0 : v = w
      · subst hv0; rw [Function.update_of_ne (by omega), Function.update_self]; exact h2 hv
      · rw [Function.update_of_ne hvw, Function.update_of_ne hv0]; exact hC v hv
  · intro u hu
    by_cases h0 : 2 * u = w
    · rw [h0, Function.update_self, Function.update_of_ne (by omega)]
      rw [h3]; have := hK u hu; rw [h0] at this; exact this
    · by_cases h1' : 2 * u + 1 = w
      · rw [Function.update_of_ne h0, h1', Function.update_self]
        rw [h3]; have := hK u hu; rw [h1'] at this; exact this
      · rw [Function.update_of_ne h0, Function.update_of_ne h1']; exact hK u hu

/-- the shape obtained by moving the part `q` to `q+1` -/
def flipUp (q : ℕ) (σ : Finset ℕ) : Finset ℕ := insert (q + 1) (σ.erase q)
/-- the shape obtained by moving the part `q+1` to `q` -/
def flipDown (q : ℕ) (σ : Finset ℕ) : Finset ℕ := insert q (σ.erase (q + 1))

lemma flipDown_flipUp (q : ℕ) {σ : Finset ℕ} (hq : q ∈ σ) (hq1 : q + 1 ∉ σ) : flipDown q (flipUp q σ) = σ := by
  unfold flipDown flipUp
  rw [erase_insert (by simp [hq1]), insert_erase hq]

lemma flipUp_flipDown (q : ℕ) {σ : Finset ℕ} (hq : q ∉ σ) (hq1 : q + 1 ∈ σ) : flipUp q (flipDown q σ) = σ := by
  unfold flipDown flipUp
  rw [erase_insert (by simp [hq]), insert_erase hq1]

lemma card_flipUp (q : ℕ) {σ : Finset ℕ} (hq : q ∈ σ) (hq1 : q + 1 ∉ σ) : (flipUp q σ).card = σ.card := by
  unfold flipUp
  rw [card_insert_of_notMem (by simp [hq1]), card_erase_of_mem hq]
  have := card_pos.mpr ⟨q, hq⟩; omega

lemma card_flipDown (q : ℕ) {σ : Finset ℕ} (hq : q ∉ σ) (hq1 : q + 1 ∈ σ) : (flipDown q σ).card = σ.card := by
  unfold flipDown
  rw [card_insert_of_notMem (by simp [hq]), card_erase_of_mem hq1]
  have := card_pos.mpr ⟨q + 1, hq1⟩; omega

/-- `flipDown` shrinks, `flipUp` grows, in shifted-diagram containment -/
lemma cont_flipDown (q : ℕ) {σ : Finset ℕ} (hq : q ∉ σ) (hq1 : q + 1 ∈ σ) : Cont (flipDown q σ) σ := by
  intro t
  have := cntGe_corner σ q hq1 hq t
  unfold flipDown; omega

lemma cont_flipUp (q : ℕ) {σ : Finset ℕ} (hq : q ∈ σ) (hq1 : q + 1 ∉ σ) : Cont σ (flipUp q σ) := by
  have h := cont_flipDown q (σ := flipUp q σ) (by simp [flipUp]) (by simp [flipUp])
  rwa [flipDown_flipUp q hq hq1] at h

/-- **Raising lemma** (dual to `lifting`). -/
theorem raising (σ ρ : Finset ℕ) (q : ℕ) (hq : q ∈ σ) (hq1 : q + 1 ∉ σ) (hc : Cont σ ρ)
    (hd : ¬ (q ∈ ρ ∧ q + 1 ∉ ρ)) : Cont (flipUp q σ) ρ := by
  intro t
  have hcorner := cntGe_corner (flipUp q σ) q (by simp [flipUp]) (by simp [flipUp]) t
  have e : insert q ((flipUp q σ).erase (q + 1)) = σ := flipDown_flipUp q hq hq1
  rw [e] at hcorner
  by_cases ht : t = q + 1
  · subst ht
    rw [if_pos rfl] at hcorner
    by_cases hr : q + 1 ∈ ρ
    · have c1 := hc (q + 1 + 1)
      have e1 := cntGe_succ ρ (q + 1)
      have e2 := cntGe_succ σ (q + 1)
      rw [if_pos hr] at e1; rw [if_neg hq1] at e2
      omega
    · have hqr : q ∉ ρ := fun h => hd ⟨h, hr⟩
      have c1 := hc q
      have e1 := cntGe_succ ρ q
      have e2 := cntGe_succ σ q
      rw [if_neg hqr] at e1; rw [if_pos hq] at e2
      omega
  · rw [if_neg ht] at hcorner
    have := hc t
    omega

lemma adm_prv {κ : Finset ℕ} {N : ℕ} {p : ℕ → Finset ℕ} (hA : Adm κ N p) {w : ℕ} (hw : w < N) :
    Cont (p w) (prv κ p w) := by
  unfold prv
  split_ifs with h0
  · subst h0; exact hA.2.1 hw
  · have := hA.2.2.1 (w - 1) (by omega)
    have e : w - 1 + 1 = w := by omega
    rw [e] at this; exact this

/-- the short-node step of a shape -/
def stepS (q : ℕ) (σ : Finset ℕ) : ℤ := (if q ∈ σ then 1 else 0) - (if q + 1 ∈ σ then 1 else 0)

lemma stepS_eq_one {q : ℕ} {σ : Finset ℕ} : stepS q σ = 1 ↔ (q ∈ σ ∧ q + 1 ∉ σ) := by
  unfold stepS; split_ifs <;> simp_all

lemma stepS_eq_neg_one {q : ℕ} {σ : Finset ℕ} : stepS q σ = -1 ↔ (q ∉ σ ∧ q + 1 ∈ σ) := by
  unfold stepS; split_ifs <;> simp_all

lemma stepS_le_zero {q : ℕ} {σ : Finset ℕ} : stepS q σ ≤ 0 ↔ ¬ (q ∈ σ ∧ q + 1 ∉ σ) := by
  unfold stepS; split_ifs <;> simp_all

lemma stepS_ge_zero {q : ℕ} {σ : Finset ℕ} : 0 ≤ stepS q σ ↔ ¬ (q ∉ σ ∧ q + 1 ∈ σ) := by
  unfold stepS; split_ifs <;> simp_all

/-- the unit walk of a chain at the short node `q` -/
def unitsS (q : ℕ) (p : ℕ → Finset ℕ) : ℕ → ℤ := fun v => stepS q (p v)

lemma unitW_unitsS (q : ℕ) (p : ℕ → Finset ℕ) (n : ℕ) : UnitW (unitsS q p) n := by
  intro v _
  unfold unitsS stepS; split_ifs <;> simp

/-- concrete lowering operator at a short node -/
noncomputable def fCS (q N : ℕ) (p : ℕ → Finset ℕ) : ℕ → Finset ℕ :=
  Function.update p (lastMin (unitsS q p) N) (flipUp q (p (lastMin (unitsS q p) N)))

/-- concrete raising operator at a short node -/
noncomputable def eCS (q N : ℕ) (p : ℕ → Finset ℕ) : ℕ → Finset ℕ :=
  Function.update p (firstMin (unitsS q p) N - 1) (flipDown q (p (firstMin (unitsS q p) N - 1)))

/-- the lowering operator on chains lifts `fW` on unit walks -/
theorem unitsS_fCS (q N : ℕ) (p : ℕ → Finset ℕ) (hF : CanF (unitsS q p) N) :
    unitsS q (fCS q N p) = fW (unitsS q p) N := by
  have hs := canF_step (unitW_unitsS q p N) hF
  set w := lastMin (unitsS q p) N with hw
  have h1 : q ∈ p w ∧ q + 1 ∉ p w := stepS_eq_one.mp hs
  funext v
  show stepS q (Function.update p w (flipUp q (p w)) v) = Function.update (unitsS q p) w (-1) v
  by_cases h : v = w
  · subst h; rw [Function.update_self, Function.update_self]
    exact stepS_eq_neg_one.mpr ⟨by simp [flipUp], by simp [flipUp]⟩
  · rw [Function.update_of_ne h, Function.update_of_ne h]; rfl

theorem unitsS_eCS (q N : ℕ) (p : ℕ → Finset ℕ) (hE : CanE (unitsS q p) N) :
    unitsS q (eCS q N p) = eW (unitsS q p) N := by
  have hs := canE_step (unitW_unitsS q p N) hE
  set w := firstMin (unitsS q p) N - 1 with hw
  have h1 : q ∉ p w ∧ q + 1 ∈ p w := stepS_eq_neg_one.mp hs
  funext v
  show stepS q (Function.update p w (flipDown q (p w)) v) = Function.update (unitsS q p) w 1 v
  by_cases h : v = w
  · subst h; rw [Function.update_self, Function.update_self]
    exact stepS_eq_one.mpr ⟨by simp [flipDown], by simp [flipDown]⟩
  · rw [Function.update_of_ne h, Function.update_of_ne h]; rfl

/-- **Lemma 3 (short node, lowering).** -/
theorem adm_fCS {κ : Finset ℕ} {N q : ℕ} (hq : 1 ≤ q) {p : ℕ → Finset ℕ} (hA : Adm κ N p)
    (hκ1 : q + 1 ∈ κ) (hκ0 : q ∉ κ) (hF : CanF (unitsS q p) N) : Adm κ N (fCS q N p) := by
  have hu := unitW_unitsS q p N
  have hs := canF_step hu hF
  have hl := canF_lastMin_lt hu hF
  set w := lastMin (unitsS q p) N with hw
  have h1 : q ∈ p w ∧ q + 1 ∉ p w := stepS_eq_one.mp hs
  unfold fCS; rw [← hw]
  refine adm_update1 hA hl ?_ ?_ ?_ ?_
  · intro x hx
    simp only [flipUp, mem_insert, mem_erase] at hx
    rcases hx with rfl | ⟨_, hx⟩
    · omega
    · exact hA.1 w hl x hx
  · have hd : ¬ (q ∈ prv κ p w ∧ q + 1 ∉ prv κ p w) := by
      unfold prv
      split_ifs with h0
      · intro ⟨h, _⟩; exact hκ0 h
      · have hle := minH_le (unitsS q p) N (show w - 1 ≤ N by omega)
        have h2 : uh (unitsS q p) w = minH (unitsS q p) N := (lastMin_spec (unitsS q p) N).2
        have e : w - 1 + 1 = w := by omega
        have h3 := uh_succ (unitsS q p) (w - 1)
        rw [e] at h3
        have : unitsS q p (w - 1) ≤ 0 := by omega
        exact stepS_le_zero.mp this
    exact raising _ _ q h1.1 h1.2 (adm_prv hA hl) hd
  · intro hw1
    have := cont_flipUp q h1.1 h1.2
    exact cont_trans (hA.2.2.1 w hw1) this
  · exact card_flipUp q h1.1 h1.2

/-- **Lemma 3 (short node, raising).** -/
theorem adm_eCS {κ : Finset ℕ} {N q : ℕ} (hq : 1 ≤ q) {p : ℕ → Finset ℕ} (hA : Adm κ N p)
    (hE : CanE (unitsS q p) N) : Adm κ N (eCS q N p) := by
  have hu := unitW_unitsS q p N
  have hs := canE_step hu hE
  have hfm := canE_firstMin_pos hE
  have hfn := (firstMin_spec (unitsS q p) N).1
  set w := firstMin (unitsS q p) N - 1 with hw
  have h1 : q ∉ p w ∧ q + 1 ∈ p w := stepS_eq_neg_one.mp hs
  unfold eCS; rw [← hw]
  refine adm_update1 hA (by omega) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [flipDown, mem_insert, mem_erase] at hx
    rcases hx with rfl | ⟨_, hx⟩
    · exact hq
    · exact hA.1 w (by omega) x hx
  · exact cont_trans (cont_flipDown q h1.1 h1.2) (adm_prv hA (by omega))
  · intro hw1
    -- the next step is ≥ 0 because `w+1` is a first minimum
    have hnn : ¬ (q + 1 ∈ p (w + 1) ∧ q ∉ p (w + 1)) := by
      have h2 : uh (unitsS q p) (w + 1) = minH (unitsS q p) N := by
        have h0 := (firstMin_spec (unitsS q p) N).2
        have e : firstMin (unitsS q p) N = w + 1 := by omega
        rw [e] at h0; exact h0
      have h3 := minH_le (unitsS q p) N (show w + 1 + 1 ≤ N by omega)
      have h4 := uh_succ (unitsS q p) (w + 1)
      have : 0 ≤ unitsS q p (w + 1) := by omega
      intro ⟨a, b⟩
      exact stepS_ge_zero.mp this ⟨b, a⟩
    exact lifting (p w) (p (w + 1)) q h1.2 h1.1 (hA.2.2.1 w hw1) hnn
  · exact card_flipDown q h1.1 h1.2

end DM3LG

#print axioms DM3LG.adm_fCS
#print axioms DM3LG.adm_eCS
