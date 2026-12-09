# Type C_m Matsumoto: record of the attempt (2026-12-08)

Goal: any two reduced words of w ∈ W(C_m) are connected by braid moves; hence D_w is independent of the reduced word.

Evidence (not proof): `evidence/matsumoto_C_check.py`, signed permutations, m = 1..4 (2, 8, 48, 384 elements; 2, 9, 209, 103484 reduced words): 0 elements with a disconnected braid-move graph.

Route examined: sign property via signed permutations. N(w) = {α ∈ Φ⁺ : ρ(w)α < 0}, ℓ' = |N|. Elementary for general m: s_i permutes Φ⁺∖{α_i}, s_iα_i = −α_i, so ℓ'(w s_i) = ℓ'(w) ± 1 and ℓ' ≤ ℓ (Coxeter length).
Precise obstruction: ℓ ≤ ℓ' needs, by induction on ℓ', the base case "ℓ'(w) = 0 ⇒ w = 1", i.e. faithfulness of ρ : W(C_m) → signed permutations on the abstract Coxeter group (equivalently |W_m| ≤ 2^m·m!). Mathlib has the Coxeter presentation but neither faithfulness of a geometric/signed-permutation representation nor the exchange condition. The classical proof of faithfulness for type B_m is a coset-enumeration induction (W_m is covered by 2m cosets of the image of W_{m−1}, so |W_m| ≤ 2m·|W_{m−1}|); then the dihedral parabolic coset argument gives the rank-two prefix lemma (A1×A1, A2, B2). Neither step is formalized here. Nothing is assumed.
