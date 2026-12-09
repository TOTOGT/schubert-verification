# Note: finite 0-Hecke algebra, Euler's arithmetic Hecke operators, Opus CKFU compositions
Separate from the Schubert proof. Labels: [E] established (Lean or standard), [L] literature, [C] conjectural/untested.

[E] Lean (LGZeroHecke): H0 m = monoid presented by T_i²=T_i, commutation (nonadjacent), braid3, braid4 (type C_m); acts on Lau m by Demazure operators (`zhHom`); on ℤ[H0] (`zhAction`); relation (D−1)² = −(D−1) i.e. the q=0 point of the Hecke quadratic (T−q)(T+1)=0 (`Hecke_q0_quadratic`).
[L] The Iwahori–Hecke algebra H_q has generators with (T−q)(T+1)=0; q=1 gives the group algebra, q=0 the 0-Hecke algebra (Norton). For PGL₂(Q_ℓ) the Iwahori–Hecke algebra has q=ℓ; the spherical Hecke algebra gives the operators T_ℓ with a_{ℓn}+ℓ a_{n/ℓ}=μ a_n (Euler1747 project docs).
[E-structural] Same family H_q, different parameters/types: Demazure (q=0, finite type C_m) vs Euler (q=ℓ, affine type Ã₁ for PGL₂). Analogy only; no map between them was constructed.
[C] Opus CKFU operator compositions: any identification with H_q relations is conjectural and untested; no relation verified.
