import Mathlib
import LGChain

/-!
# LGChainLong — Littelmann's Lemma 3 at the long node of type C

At the long node the unit walk lives on *pairs* of segments `(p (2u), p (2u+1))`:
`aL σ τ = [1 ∉ τ] - [1 ∈ σ]` (up pair `+1`: neither contains the part 1; zero pair; down pair `-1`: both do).
The lowering operator inserts the part `1` into both shapes of the last-minimum pair, the raising operator
erases it.  The diagonal parity condition (`#p (2u) = #p (2u+1)`) is what makes `(yes,no)` pairs impossible
(`parity_one`) and keeps the flipped pairs admissible.
-/
namespace DM3LG
open Finset

lemma cntGe_insert_one (a : Finset ℕ) (h : 1 ∉ a) (t : ℕ) :
    cntGe (insert 1 a) t = cntGe a t + (if t ≤ 1 then 1 else 0) := by
  unfold cntGe
  rw [filter_insert]
  by_cases ht : t ≤ 1
  · rw [if_pos ht, card_insert_of_notMem (by simp [h]), if_pos ht]
  · rw [if_neg ht, if_neg ht]; simp

lemma cntGe_erase_one (a : Finset ℕ) (h : 1 ∈ a) (t : ℕ) :
    cntGe (a.erase 1) t + (if t ≤ 1 then 1 else 0) = cntGe a t := by
  have := cntGe_insert_one (a.erase 1) (by simp) t
  rw [insert_erase h] at this
  omega

lemma cntGe_zero_one (a : Finset ℕ) (h : ∀ x ∈ a, 1 ≤ x) : cntGe a 0 = cntGe a 1 := by
  unfold cntGe; congr 1; apply filter_congr; intro x hx; have := h x hx; omega

lemma cont_insert_both {a b : Finset ℕ} (hc : Cont a b) (ha : 1 ∉ a) (hb : 1 ∉ b) :
    Cont (insert 1 a) (insert 1 b) := by
  intro t; rw [cntGe_insert_one a ha, cntGe_insert_one b hb]; have := hc t; omega

lemma cont_self_insert {a : Finset ℕ} (ha : 1 ∉ a) : Cont a (insert 1 a) := by
  intro t; rw [cntGe_insert_one a ha]; omega

lemma cont_erase_self {a : Finset ℕ} (ha : 1 ∈ a) : Cont (a.erase 1) a := by
  intro t; have := cntGe_erase_one a ha t; omega

lemma cont_erase_both {a b : Finset ℕ} (hc : Cont a b) (ha : 1 ∈ a) (hb : 1 ∈ b) :
    Cont (a.erase 1) (b.erase 1) := by
  intro t; have h1 := cntGe_erase_one a ha t; have h2 := cntGe_erase_one b hb t; have := hc t; omega

/-- raising the part `1` into a shape strictly below `ρ` -/
lemma raise_one {σ ρ : Finset ℕ} (hpos : ∀ x ∈ σ, 1 ≤ x) (h1 : 1 ∉ σ) (h2 : 1 ∈ ρ) (hc : Cont σ ρ) :
    Cont (insert 1 σ) ρ := by
  intro t
  rw [cntGe_insert_one σ h1]
  have c2 := hc (1 + 1)
  have e1 := cntGe_succ ρ 1
  have e2 := cntGe_succ σ 1
  rw [if_pos h2] at e1; rw [if_neg h1] at e2
  have z1 := cntGe_zero_one σ hpos
  have z2 : cntGe ρ 0 = cntGe ρ 1 + (if 0 ∈ ρ then 1 else 0) := cntGe_succ ρ 0
  by_cases ht : t ≤ 1
  · rw [if_pos ht]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · omega
    · omega
  · rw [if_neg ht]; have := hc t; omega

/-- lowering: erasing the part `1` from the shape above -/
lemma lower_one {l σ : Finset ℕ} (hpos : ∀ x ∈ l, 1 ≤ x) (h1 : 1 ∉ l) (h2 : 1 ∈ σ) (hc : Cont l σ) :
    Cont l (σ.erase 1) := by
  intro t
  have e := cntGe_erase_one σ h2 t
  have c2 := hc (1 + 1)
  have e1 := cntGe_succ l 1
  have e2 := cntGe_succ σ 1
  rw [if_neg h1] at e1; rw [if_pos h2] at e2
  have z1 := cntGe_zero_one l hpos
  have z2 : cntGe σ 0 = cntGe σ 1 + (if 0 ∈ σ then 1 else 0) := cntGe_succ σ 0
  by_cases ht : t ≤ 1
  · rw [if_pos ht] at e
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · omega
    · omega
  · rw [if_neg ht] at e; have := hc t; omega

/-- double-index update of an admissible chain at an even position -/
lemma adm_update2 {κ : Finset ℕ} {N : ℕ} {p : ℕ → Finset ℕ} (hA : Adm κ N p) {w : ℕ} (hw : 2 * w + 1 < N)
    {σ τ : Finset ℕ} (hσ : ∀ x ∈ σ, 1 ≤ x) (hτ : ∀ x ∈ τ, 1 ≤ x) (h1 : Cont σ (prv κ p (2 * w)))
    (h2 : Cont τ σ) (h3 : 2 * w + 2 < N → Cont (p (2 * w + 2)) τ) (h4 : σ.card = τ.card) :
    Adm κ N (Function.update (Function.update p (2 * w) σ) (2 * w + 1) τ) := by
  obtain ⟨hP, hC0, hC, hK⟩ := hA
  have key : ∀ v, Function.update (Function.update p (2 * w) σ) (2 * w + 1) τ v =
      if v = 2 * w + 1 then τ else if v = 2 * w then σ else p v := by
    intro v
    by_cases a : v = 2 * w + 1
    · subst a; simp
    · by_cases b : v = 2 * w
      · subst b; rw [Function.update_of_ne (by omega), Function.update_self]; simp
      · rw [Function.update_of_ne a, Function.update_of_ne b]; simp [a, b]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv x hx
    rw [key] at hx
    split_ifs at hx with a b
    · exact hτ x hx
    · exact hσ x hx
    · exact hP v hv x hx
  · intro hN
    rw [key]
    by_cases h0 : 2 * w = 0
    · have : (0 : ℕ) ≠ 2 * w + 1 := by omega
      rw [if_neg (by omega), if_pos (by omega)]
      simpa [prv, h0] using h1
    · rw [if_neg (by omega), if_neg (by omega)]; exact hC0 hN
  · intro v hv
    rw [key, key]
    by_cases a : v + 1 = 2 * w + 1
    · have hv' : v = 2 * w := by omega
      subst hv'; simp [h2]
    · by_cases b : v + 1 = 2 * w
      · rw [if_neg a, if_pos b, if_neg (by omega), if_neg (by omega)]
        have e : prv κ p (2 * w) = p v := by unfold prv; rw [if_neg (by omega)]; congr 1; omega
        rw [← e]; exact h1
      · by_cases c : v = 2 * w + 1
        · rw [if_neg a, if_neg b, if_pos c]
          have e : v + 1 = 2 * w + 2 := by omega
          rw [e]; exact h3 (by omega)
        · by_cases d : v = 2 * w
          · exfalso; omega
          · rw [if_neg a, if_neg b, if_neg c, if_neg d]; exact hC v hv
  · intro u hu
    rw [key, key]
    by_cases a : u = w
    · subst a
      rw [if_neg (by omega), if_pos rfl, if_pos rfl]; exact h4
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hK u hu

/-- the long-node step of a pair -/
def aL (σ τ : Finset ℕ) : ℤ := (if 1 ∈ τ then 0 else 1) - (if 1 ∈ σ then 1 else 0)

lemma aL_eq_one {σ τ : Finset ℕ} : aL σ τ = 1 ↔ (1 ∉ σ ∧ 1 ∉ τ) := by
  unfold aL; split_ifs <;> simp_all

lemma aL_eq_neg_one {σ τ : Finset ℕ} : aL σ τ = -1 ↔ (1 ∈ σ ∧ 1 ∈ τ) := by
  unfold aL; split_ifs <;> simp_all

/-- the pair walk of a chain -/
def unitsL (p : ℕ → Finset ℕ) : ℕ → ℤ := fun u => aL (p (2 * u)) (p (2 * u + 1))

lemma unitW_unitsL (p : ℕ → Finset ℕ) (n : ℕ) : UnitW (unitsL p) n := by
  intro v _
  unfold unitsL aL; split_ifs <;> simp

/-- concrete lowering operator at the long node (`j` pairs) -/
noncomputable def fCL (j : ℕ) (p : ℕ → Finset ℕ) : ℕ → Finset ℕ :=
  Function.update (Function.update p (2 * lastMin (unitsL p) j) (insert 1 (p (2 * lastMin (unitsL p) j))))
    (2 * lastMin (unitsL p) j + 1) (insert 1 (p (2 * lastMin (unitsL p) j + 1)))

/-- concrete raising operator at the long node -/
noncomputable def eCL (j : ℕ) (p : ℕ → Finset ℕ) : ℕ → Finset ℕ :=
  Function.update (Function.update p (2 * (firstMin (unitsL p) j - 1)) ((p (2 * (firstMin (unitsL p) j - 1))).erase 1))
    (2 * (firstMin (unitsL p) j - 1) + 1) ((p (2 * (firstMin (unitsL p) j - 1) + 1)).erase 1)

theorem unitsL_fCL (j : ℕ) (p : ℕ → Finset ℕ) (hF : CanF (unitsL p) j) :
    unitsL (fCL j p) = fW (unitsL p) j := by
  have hs := canF_step (unitW_unitsL p j) hF
  set w := lastMin (unitsL p) j with hw
  have h1 : 1 ∉ p (2 * w) ∧ 1 ∉ p (2 * w + 1) := aL_eq_one.mp hs
  funext u
  show aL (Function.update (Function.update p (2 * w) (insert 1 (p (2 * w)))) (2 * w + 1) (insert 1 (p (2 * w + 1))) (2 * u))
      (Function.update (Function.update p (2 * w) (insert 1 (p (2 * w)))) (2 * w + 1) (insert 1 (p (2 * w + 1))) (2 * u + 1))
      = Function.update (unitsL p) w (-1) u
  by_cases h : u = w
  · subst h
    rw [Function.update_self]
    rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
    exact aL_eq_neg_one.mpr ⟨by simp, by simp⟩
  · rw [Function.update_of_ne h]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rfl

theorem unitsL_eCL (j : ℕ) (p : ℕ → Finset ℕ) (hE : CanE (unitsL p) j) :
    unitsL (eCL j p) = eW (unitsL p) j := by
  have hs := canE_step (unitW_unitsL p j) hE
  set w := firstMin (unitsL p) j - 1 with hw
  have h1 : 1 ∈ p (2 * w) ∧ 1 ∈ p (2 * w + 1) := aL_eq_neg_one.mp hs
  funext u
  show aL (Function.update (Function.update p (2 * w) ((p (2 * w)).erase 1)) (2 * w + 1) ((p (2 * w + 1)).erase 1) (2 * u))
      (Function.update (Function.update p (2 * w) ((p (2 * w)).erase 1)) (2 * w + 1) ((p (2 * w + 1)).erase 1) (2 * u + 1))
      = Function.update (unitsL p) w 1 u
  by_cases h : u = w
  · subst h
    rw [Function.update_self]
    rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
    exact aL_eq_one.mpr ⟨by simp, by simp⟩
  · rw [Function.update_of_ne h]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rfl

end DM3LG
