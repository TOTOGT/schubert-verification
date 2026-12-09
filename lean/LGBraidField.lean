import Mathlib

/-!
# LGBraidField — rank-two relations for divided differences over a field

`ddf p s x = (x - p * s x) / (1 - p)`; the three Coxeter-type relations
(commutation, braid of length 3, braid of length 4) as rational-function identities.
-/
namespace DM3LG
section
variable {K : Type*} [Field K]

/-- divided difference `(x - p·s(x))/(1-p)` on a field with automorphism `s`. -/
noncomputable def ddf (p : K) (s : K →+* K) (x : K) : K := (x - p * s x) / (1 - p)

theorem comm_field (s t : K →+* K) (p q : K)
    (hs2 : ∀ y, s (s y) = y) (ht2 : ∀ y, t (t y) = y) (hst : ∀ y, s (t y) = t (s y))
    (hsp : s p = p⁻¹) (hsq : s q = q) (htp : t p = p) (htq : t q = q⁻¹)
    (hp : p ≠ 0) (hq : q ≠ 0) (h1 : 1 - p ≠ 0) (h2 : 1 - q ≠ 0) (x : K) :
    ddf p s (ddf q t x) = ddf q t (ddf p s x) := by
  have nz : ∀ a b : K, a ≠ 0 → b = -a → b ≠ 0 := fun a b ha e => by rw [e]; exact neg_ne_zero.mpr ha
  have h4 : 1 - p⁻¹ ≠ 0 := by
    have : 1 - p⁻¹ = -(1 - p) / p := by field_simp; ring
    rw [this]; exact div_ne_zero (neg_ne_zero.mpr h1) hp
  have h5 : 1 - q⁻¹ ≠ 0 := by
    have : 1 - q⁻¹ = -(1 - q) / q := by field_simp; ring
    rw [this]; exact div_ne_zero (neg_ne_zero.mpr h2) hq
  have e1 : p - 1 ≠ 0 := nz _ _ h1 (by ring)
  have e2 : q - 1 ≠ 0 := nz _ _ h2 (by ring)
  have f1 : -1 + p ≠ 0 := nz _ _ h1 (by ring)
  have f2 : -1 + q ≠ 0 := nz _ _ h2 (by ring)
  unfold ddf
  simp only [map_sub, map_mul, map_div₀, map_one, hsp, hsq, htp, htq, hst, map_inv₀]
  field_simp
  ring

theorem braid3_field (s t : K →+* K) (p q : K)
    (hs2 : ∀ y, s (s y) = y) (ht2 : ∀ y, t (t y) = y) (hsts : ∀ y, s (t (s y)) = t (s (t y)))
    (hsp : s p = p⁻¹) (hsq : s q = q * p) (htp : t p = p * q) (htq : t q = q⁻¹)
    (hp : p ≠ 0) (hq : q ≠ 0) (h1 : 1 - p ≠ 0) (h2 : 1 - q ≠ 0) (h3 : 1 - p * q ≠ 0) (x : K) :
    ddf p s (ddf q t (ddf p s x)) = ddf q t (ddf p s (ddf q t x)) := by
  have h4 : 1 - p⁻¹ ≠ 0 := by
    have : 1 - p⁻¹ = -(1 - p) / p := by field_simp; ring
    rw [this]; exact div_ne_zero (neg_ne_zero.mpr h1) hp
  have h5 : 1 - q⁻¹ ≠ 0 := by
    have : 1 - q⁻¹ = -(1 - q) / q := by field_simp; ring
    rw [this]; exact div_ne_zero (neg_ne_zero.mpr h2) hq
  have h6 : 1 - q * p ≠ 0 := by rw [mul_comm]; exact h3
  have nz : ∀ a b : K, a ≠ 0 → b = -a → b ≠ 0 := fun a b ha e => by rw [e]; exact neg_ne_zero.mpr ha
  have e1 : p - 1 ≠ 0 := nz _ _ h1 (by ring)
  have e2 : q - 1 ≠ 0 := nz _ _ h2 (by ring)
  have e3 : p * q - 1 ≠ 0 := nz _ _ h3 (by ring)
  have f1 : -1 + p ≠ 0 := nz _ _ h1 (by ring)
  have f2 : -1 + q ≠ 0 := nz _ _ h2 (by ring)
  have f3 : -1 + p * q ≠ 0 := nz _ _ h3 (by ring)
  have g3 : -1 + q * p ≠ 0 := nz _ _ h3 (by ring)
  have g4 : q * p - 1 ≠ 0 := nz _ _ h3 (by ring)
  unfold ddf
  simp only [map_sub, map_mul, map_div₀, map_one, hsp, hsq, htp, htq, hs2, ht2, hsts]
  field_simp
  ring

theorem braid4_field (s t : K →+* K) (p q : K)
    (hs2 : ∀ y, s (s y) = y) (ht2 : ∀ y, t (t y) = y) (hstst : ∀ y, s (t (s (t y))) = t (s (t (s y))))
    (hsp : s p = p⁻¹) (hsq : s q = q * p ^ 2) (htp : t p = p * q) (htq : t q = q⁻¹)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hm : ∀ a b : ℕ, (a ≠ 0 ∨ b ≠ 0) → 1 - p ^ a * q ^ b ≠ 0) (x : K) :
    ddf p s (ddf q t (ddf p s (ddf q t x))) = ddf q t (ddf p s (ddf q t (ddf p s x))) := by
  have nz : ∀ a b : K, a ≠ 0 → b = -a → b ≠ 0 := fun a b ha e => by rw [e]; exact neg_ne_zero.mpr ha
  have inv1 : ∀ a b : ℕ, (a ≠ 0 ∨ b ≠ 0) → 1 - (p ^ a * q ^ b)⁻¹ ≠ 0 := by
    intro a b h
    have h0 : p ^ a * q ^ b ≠ 0 := mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hq)
    have : 1 - (p ^ a * q ^ b)⁻¹ = -(1 - p ^ a * q ^ b) / (p ^ a * q ^ b) := by field_simp; ring
    rw [this]; exact div_ne_zero (neg_ne_zero.mpr (hm a b h)) h0
  have r1 : p⁻¹ * (q * p ^ 2) = q * p := by field_simp
  have r2 : q * p ^ 2 * p⁻¹ ^ 2 = q := by field_simp
  have r3 : q⁻¹ * (p * q) ^ 2 = p ^ 2 * q := by field_simp
  have r4 : p * q * q⁻¹ = p := by field_simp
  have r5 : (q * p ^ 2)⁻¹ * (q * p) ^ 2 = q := by field_simp
  have r6 : p⁻¹ ^ 2 * (q * p ^ 2) = q := by field_simp
  have r7 : q⁻¹ * (p * q) = p := by field_simp
  have F : ∀ m : K, 1 - m ≠ 0 → (m - 1 ≠ 0 ∧ -1 + m ≠ 0) := fun m h =>
    ⟨nz _ _ h (by ring), nz _ _ h (by ring)⟩
  have n1 : 1 - p ≠ 0 := by simpa using hm 1 0 (by simp)
  have n2 : 1 - q ≠ 0 := by simpa using hm 0 1 (by simp)
  have n3 : 1 - p * q ≠ 0 := by simpa using hm 1 1 (by simp)
  have n4 : 1 - q * p ≠ 0 := by rw [mul_comm]; exact n3
  have n5 : 1 - p ^ 2 * q ≠ 0 := by simpa using hm 2 1 (by simp)
  have n6 : 1 - q * p ^ 2 ≠ 0 := by rw [mul_comm]; exact n5
  have i1 : 1 - p⁻¹ ≠ 0 := by simpa using inv1 1 0 (by simp)
  have i2 : 1 - q⁻¹ ≠ 0 := by simpa using inv1 0 1 (by simp)
  have i3 : 1 - (p * q)⁻¹ ≠ 0 := by simpa using inv1 1 1 (by simp)
  have i4 : 1 - (q * p ^ 2)⁻¹ ≠ 0 := by rw [mul_comm]; simpa using inv1 2 1 (by simp)
  obtain ⟨n1', n1''⟩ := F _ n1
  obtain ⟨n2', n2''⟩ := F _ n2
  obtain ⟨n3', n3''⟩ := F _ n3
  obtain ⟨n4', n4''⟩ := F _ n4
  obtain ⟨n5', n5''⟩ := F _ n5
  obtain ⟨n6', n6''⟩ := F _ n6
  obtain ⟨i1', i1''⟩ := F _ i1
  obtain ⟨i2', i2''⟩ := F _ i2
  obtain ⟨i3', i3''⟩ := F _ i3
  obtain ⟨i4', i4''⟩ := F _ i4
  unfold ddf
  simp only [map_sub, map_mul, map_div₀, map_one, hsp, hsq, htp, htq, hs2, ht2, hstst, map_pow, map_inv₀, r1, r2, r3, r4, r5, r6, r7]
  field_simp
  ring

end
end DM3LG
