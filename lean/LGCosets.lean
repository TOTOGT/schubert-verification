import Mathlib
import LGCoxeter

/-!
# LGCosets — start of the constructive type C coset development (abstract Coxeter group `WC m`)

Proved from the Coxeter presentation only: the Coxeter relations as commutation/braid equalities in the
abstract group, and the closure identities for the first half (`ε`-type) of the coset representatives
`r_n = s_n s_{n-1} ⋯ s_0` of `W / ⟨s_1,…,s_{m-1}⟩`.  The cardinality bound, faithfulness and the
rank-two prefix lemma are NOT proved here.
-/
namespace DM3LG

section generic
variable {W : Type*} [Group W] (s t : W)

theorem comm_of_pow2 (hs : s * s = 1) (ht : t * t = 1) (h : (s * t) ^ 2 = 1) : s * t = t * s := by
  have h1 : s * t * (s * t) = 1 := by simpa [pow_two] using h
  have h2 : s * t * s = t := by
    have : s * t * s * t = 1 := by simpa [mul_assoc] using h1
    calc s * t * s = s * t * s * (t * t) := by rw [ht, mul_one]
      _ = (s * t * s * t) * t := by simp [mul_assoc]
      _ = t := by rw [this, one_mul]
  calc s * t = s * t * (s * s) := by rw [hs, mul_one]
    _ = (s * t * s) * s := by simp [mul_assoc]
    _ = t * s := by rw [h2]

theorem braid_of_pow3 (hs : s * s = 1) (ht : t * t = 1) (h : (s * t) ^ 3 = 1) :
    s * t * s = t * s * t := by
  have h1 : s * t * s * t * s * t = 1 := by simpa [pow_succ, mul_assoc] using h
  have h2 : (t * s * t) * (t * s * t) = 1 := by
    calc (t * s * t) * (t * s * t) = t * s * (t * t) * s * t := by simp [mul_assoc]
      _ = t * (s * s) * t := by rw [ht]; simp [mul_assoc]
      _ = 1 := by rw [hs]; simpa using ht
  calc s * t * s = s * t * s * ((t * s * t) * (t * s * t)) := by rw [h2, mul_one]
    _ = (s * t * s * t * s * t) * (t * s * t) := by simp [mul_assoc]
    _ = t * s * t := by rw [h1, one_mul]

end generic

variable {m : ℕ}

/-- simple generators of the abstract group -/
noncomputable abbrev sg (i : Fin m) : WC m := (csC m).simple i

theorem sg_sq (i : Fin m) : sg i * sg i = 1 := (csC m).simple_mul_simple_self i

theorem sg_comm {i j : Fin m} (h : i.val + 1 < j.val) : sg i * sg j = sg j * sg i := by
  have := (csC m).simple_mul_simple_pow i j
  have hM : (CoxeterMatrix.B m) i j = 2 := by
    rw [Bval, if_neg (fun e => by rw [e] at h; omega), if_neg (by omega), if_neg (by omega)]
  rw [hM] at this
  exact comm_of_pow2 _ _ (sg_sq i) (sg_sq j) this

theorem sg_braid3 {i j : Fin m} (hj : j.val = i.val + 1) (hjs : j.val + 1 < m) :
    sg i * sg j * sg i = sg j * sg i * sg j := by
  have := (csC m).simple_mul_simple_pow i j
  have hM : (CoxeterMatrix.B m) i j = 3 := by
    rw [Bval, if_neg (fun e => by rw [e] at hj; omega), if_neg (by omega), if_pos (Or.inr hj.symm)]
  rw [hM] at this
  exact braid_of_pow3 _ _ (sg_sq i) (sg_sq j) this

/-- nat-indexed generators (identity outside the range) -/
noncomputable def gen (m : ℕ) (k : ℕ) : WC m := if h : k < m then sg ⟨k, h⟩ else 1

theorem gen_of_lt {k : ℕ} (h : k < m) : gen m k = sg ⟨k, h⟩ := by simp [gen, h]

theorem gen_comm {k l : ℕ} (hl : l < m) (h : k + 2 ≤ l) : gen m k * gen m l = gen m l * gen m k := by
  rw [gen_of_lt hl, gen_of_lt (by omega : k < m)]
  exact sg_comm (by simp; omega)

theorem gen_braid3 {k : ℕ} (hk : k + 2 < m) :
    gen m k * gen m (k + 1) * gen m k = gen m (k + 1) * gen m k * gen m (k + 1) := by
  rw [gen_of_lt (by omega : k + 1 < m), gen_of_lt (by omega : k < m)]
  exact sg_braid3 (by simp) (by simp; omega)

/-- `r_n = s_n s_{n-1} ⋯ s_0` -/
noncomputable def repE (m : ℕ) : ℕ → WC m
  | 0 => gen m 0
  | n + 1 => gen m (n + 1) * repE m n

theorem gen_comm_repE {k n : ℕ} (hk : n + 2 ≤ k) (hkm : k < m) : gen m k * repE m n = repE m n * gen m k := by
  induction n with
  | zero => simp only [repE]; exact (gen_comm hkm (by omega)).symm
  | succ n ih =>
    simp only [repE]
    rw [← mul_assoc, (gen_comm hkm (by omega)).symm, mul_assoc, ih (by omega), ← mul_assoc]

theorem gen_sq (k : ℕ) : gen m k * gen m k = 1 := by
  unfold gen; split_ifs with h
  · exact sg_sq _
  · simp

/-- `s_n · r_n = r_{n-1}` -/
theorem gen_mul_repE_succ (n : ℕ) : gen m (n + 1) * repE m (n + 1) = repE m n := by
  simp only [repE]; rw [← mul_assoc, gen_sq, one_mul]

theorem closure_step (n : ℕ) (hn : n + 2 < m) :
    gen m n * (gen m (n + 1) * repE m n) = (gen m (n + 1) * repE m n) * gen m (n + 1) := by
  cases n with
  | zero =>
    simp only [repE]
    have := gen_braid3 (m := m) (k := 0) hn
    simpa [mul_assoc] using this
  | succ n' =>
    simp only [repE]
    have hb := gen_braid3 (m := m) (k := n' + 1) hn
    have hc := gen_comm_repE (m := m) (k := n' + 1 + 1) (n := n') (by omega) (by omega)
    calc gen m (n'+1) * (gen m (n'+1+1) * (gen m (n'+1) * repE m n'))
        = (gen m (n'+1) * gen m (n'+1+1) * gen m (n'+1)) * repE m n' := by simp only [mul_assoc]
      _ = (gen m (n'+1+1) * gen m (n'+1) * gen m (n'+1+1)) * repE m n' := by rw [hb]
      _ = gen m (n'+1+1) * (gen m (n'+1) * (gen m (n'+1+1) * repE m n')) := by simp only [mul_assoc]
      _ = gen m (n'+1+1) * (gen m (n'+1) * (repE m n' * gen m (n'+1+1))) := by rw [hc]
      _ = (gen m (n'+1+1) * (gen m (n'+1) * repE m n')) * gen m (n'+1+1) := by simp only [mul_assoc]

/-- closure: `s_k r_n = r_n s_{k+1}` for `k < n`, `n+1 < m` -/
theorem gen_mul_repE : ∀ {n : ℕ}, n + 1 < m → ∀ {k : ℕ}, k < n → gen m k * repE m n = repE m n * gen m (k + 1) := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro hn k hk
    have hk' : k ≤ n := by omega
    rcases Nat.lt_or_eq_of_le hk' with hkn | hkn
    · simp only [repE]
      rw [← mul_assoc, gen_comm (k := k) (l := n + 1) (by omega) (by omega), mul_assoc, ih (by omega) hkn, ← mul_assoc]
    · subst hkn
      simp only [repE]
      exact closure_step k (by omega)

end DM3LG

#print axioms DM3LG.gen_mul_repE
#print axioms DM3LG.gen_mul_repE_succ
#print axioms DM3LG.gen_comm_repE
#print axioms DM3LG.sg_braid3
#print axioms DM3LG.sg_comm
