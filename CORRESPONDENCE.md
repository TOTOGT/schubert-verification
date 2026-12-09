# Schubert project — Lemma 3.1, Lemma 3.2, Prop 3.3: manuscript ↔ Lean (dm3-lab scratch corpus)

Toolchain: Lean 4.32.0 + its Mathlib (NOT Dan's pin v4.34.1 / d13f23b; pinned replay still BLOCKED).
Clean build: `./build.sh` (9 modules rc=0). 127 declarations audited (transcripts/LGAudit.txt): axioms ⊆ {propext, Classical.choice, Quot.sound}; no `sorry`, no new axioms.
Dan's `IdealRows.lean` is reused UNCHANGED (sha256 3302b961…3c68, third-party-unchanged/); nothing is pushed, nothing is sent, Dan's repository is untouched.

## Status classes
* PROVED (Lean, unconditional): everything in the table below.
* STATED, not derived (honest inputs): (i) the list of positive roots of C_m; (ii) `ell` (= #{β>0 : ⟨μ,β^∨⟩<0}) is used as the length function on W/W_ω, i.e. equality with the Coxeter length of the minimal coset representative is the classical fact the manuscript also cites ("inversion count of w_μ"), not formalised; (iii) Bruhat covers on W/W_ω are taken as reflection moves with length +1; (iv) coordinates re-indexed t = m−i.
* ENCODING choice: the sequence (τ_1>…>τ_s; a_1<…<a_{s−1}<1) is the finite set {(a_i,τ_i)} with a_s=1 (`IndPath`); sorting recovers the sequence (not formalised).
* CLASSICAL INPUTS, NOT FORMALISED: (G1) Demazure character formula + vanishing; (LS) Littelmann.
* FINITE COMPUTATIONAL EVIDENCE: evidence/demazure_vs_maps.py.

## Table
| Manuscript | Lean (namespace DM3LG) | File |
|---|---|---|
| root/coroot data of C_m, pairing ⟨μ,β^∨⟩, reflection s_β | `rootVec`, `coroot` (=2β/(β,β)), `pair`, `refl`; `pair_minus/plus/long`, `refl_minus/plus/long` (computed) | LGTypeC |
| W·ω = sign vectors (Wω={±1}^m) | `InOrbit`, `inOrbit_iff` | LGTypeC |
| Lemma 3.1(a) dim X_μ = #{α>0 : ⟨μ,α^∨⟩<0} = Σ(m−i+1) | `ell_ofSet` | LGTypeC |
| Lemma 3.1(b) covers are the two moves (replace p by p+1 / add part 1; ε_i+ε_k never a cover) | `cov_iff`, `cov_minus`, `cov_plus` (False), `cov_long`, `cov_witness` | LGTypeC |
| Lemma 3.1(b) each cover adds exactly one box | `diag_move1`, `diag_move2`, `lemma31` | LGRows |
| Lemma 3.1(c) bond = 1 diagonal / 2 off-diagonal | `lemma31` (`pair = if x.1 = x.2 then 1 else 2`, exact value), `lemma31_abs`, `bond_move1/2` | LGRows/LGTypeC |
| "Bruhat order on Wλ is inclusion of shifted diagrams" | `bru_iff`, `add_box`, `diag_subset_of_bru` | LGRows |
| shifted diagram D(κ) | `diag S := Rows (rowLen S)` (Dan's `Rows`); `rowLen_strict`, `rowLen_at`, `diag_injective` | LGRows |
| a-chain, bond scaling by j (pair of jω) | `AStep`, `AChain`, `pair_smul`, `astep_iff_cov` | LGAdmissible/LGTypeC |
| Lemma 3.2 (both directions) | `achain_necessary`, `achain_sufficient`, `lemma32` | LGAdmissible |
| order ideals of P_κ are shifted diagrams | `lowerSet_diag`, `exists_S_of_strict`, `lsOf_injective` (uses Dan's `rows_reconstruct`, `extracted_strict`) | LGLowerSets |
| LS path of shape jω, initial direction ≤ κ (independent definition) | `IndPath` | LGLSEquiv |
| equivalence with the LS-parity model | `IndPath.toLS`, `ofLS`, `indEquiv` | LGLSEquiv |
| Prop 3.3 (j≥1): paths ↔ maps | `indEquivParity`, `indEquivMono` (= indEquiv ∘ `pathEquiv`/`pathEquivMono`), `card_ind_eq` | LGLSEquiv |
| combinatorial bijection (earlier deliverable) | `pathEquiv`, `pathEquivMono`, edge cases | LGPathBijection |
| Thm 1.1(a) given the classical count identity | `theorem11a_of_classical_inputs` (hypothesis `hLS` = (G1)+(LS) specialised to counts; NOT proved) | LGConditional |

`LSPath` (LGPathBijection) is no longer a definitional input: `IndPath` is defined from bonds and Bruhat chains, and `indEquiv` proves it equals the parity model.

## Not done / limits
* j=0 handled in LGPathBijection (`lsPath_zero_empty`, `parityMap_zero_unique`), not re-proved for `IndPath`.
* The literal converse in the manuscript sentence "(b) the covers are exactly the moves for which D(κ(s_βμ)) is D(κ(μ)) plus one box" is proved in the stronger classification form (`cov_iff`); the abstract converse "any β-move adding one box is a cover" is not separately stated.
* Manuscript's Lemma 3.1(a) identification dim X_μ = ℓ(w_μ) (geometry) is not formalised.

## Demazure / Lemma 2.2 / Lemma 2.3 modules (added 2026-12-08)

| Manuscript | Lean (lean/) | Status |
|---|---|---|
| Demazure operator, string formula, 3 cases (n≥0, n=-1, n≤-2) | LGDemazure: `RankOne.Dm`, `Dm_nonneg`, `Dm_neg_one`, `Dm_le_neg_two` | proved |
| D_i f = (f − s_i f)/(1−e^{−α}) + s_i f, denominator-free | `Dm_dd`, `D_dd` : (1−e^{−α})·D f = f − e^{−α}·s f | proved, all f |
| D_i² = D_i | `D_idem` (via `sA_D`, `D_of_invariant`, `one_sub_ne_zero`) | proved |
| ε(D e^μ) = ⟨μ,α^∨⟩+1 | `aug_Dm` | proved |
| type C simple roots, ω_m | `alphaC`, `cC`, `simpleRO`, `omegaC` | defined (standard labelling) |
| Lemma 2.3: D_m e^{−ω_m}=0 | `D_last_anchor`, `Dword_anchor_vanish` | proved (algebraic) |
| every nonempty diagram has a word ending in the long node | LGDescent: `descent_word`, `vanish_of_descent_word` | proved for sign vectors W·ω |
| Lemma 2.2: P_w(λ)=ε(D_w e^λ) polynomial, deg ≤ ℓ | LGPoly `augD_degLE`; LGPolyBridge `hilbert_poly`, `hilbert_poly_anchor` | proved algebraically (finite differences → ℚ[X]); NOT via germs |

Open / not claimed: braid and commutation relations for D_i (not proved); the germ/m-adic
filtration inclusion D_i(m^k) ⊆ m^{k−1} (manuscript's own proof route) not formalized;
Coxeter-length = ell and Bruhat identification with the Weyl quotient; word-independence of D_w;
the geometric identification H_κ(−1)=0 and the weighted character identity; (G1), (LS).
`vanish_of_descent_word` gives a specific word, not "D_{w_κ}" for a reduced word of w_κ.

---
## Extended correspondence (2026-12-08, fourth pass)

| Manuscript / classical object | Lean object | Status |
|---|---|---|
| Demazure operators D_i = (f − e^{−α_i} s_i f)/(1 − e^{−α_i}), string formula | `LGDemazure.D`, `D_dd`, `Dm` | proved (divided-difference identity, idempotence, s-invariance) |
| Lemma 2.2 (polynomiality of H_κ(j)) | `LGPoly`/`LGPolyBridge.hilbert_poly` | **alternative proof** by finite differences; NOT the germ/𝔪-adic argument (not formalized) |
| Lemma 2.3 (H_κ(−1)=0) | `hilbert_poly_anchor`, `anchor_all_reduced` | proved for every reduced word of a minimal representative |
| Braid relations, type C_m | `D_comm_C`, `D_braid3_C`, `D_braid4_C` | proved (all m) |
| Weyl group W(C_m), Coxeter length | `csC m` (Mathlib `CoxeterMatrix.B m`), `rho`, `IsMinRep`, `nu` | ν = Coxeter length of minimal reps: proved |
| 0-Hecke algebra | `LGZeroHecke.H0`, `zhAction`, `Hecke_q0_quadratic` | proved on the presentation |
| Matsumoto / reduced-word independence | — | **OPEN**; exact missing lemma and attempt in MATSUMOTO-ATTEMPT.md; Todd–Coxeter confirms presented order = 2^m m! for m ≤ 4 (evidence) |
| Manuscript orbit labelling (`ofSet`, `ell`, `PRoot`, `pair`, `refl`; coordinate t = m−i) | `LGFidelity` | **proved**: `castWt_signOfSet`, `ell_ofSet_eq_nu`, `pair_msRoot`, `rootVec_msRoot`, `castWt_sL` (our simple reflections = manuscript reflections under the reversal t = rev j) |
| LS endpoint weight Σ(a_i − a_{i−1}) j τ_i(ω) | `endpt`, `wtMap_eq_endpt`, `endpt_integral` | proved equal to the explicit level-set weight; integral |
| Weighted character identity D_{w_μ} e^{jω} = Σ_G e^{wt G} | `WeightedIdConcrete` | **hypothesis (Prop)**; 104/104 computational cases; fibre-wise string decomposition refuted (cover_fibre_probe.py) |
| Count identity | `AlgCharW`, `algCharW_of_weighted` | hypothesis; implied by WeightedIdConcrete |
| (G1) H_κ(j) = dim H⁰(X_κ, L^j) = aug of Demazure character | `GeomIdW` | explicit classical dependency; H arbitrary function, NOT a constructed Hilbert polynomial |
| Theorem 1.1(a) | `theorem11a_canonical` (canonical descent word, no Matsumoto), `theorem11a_split`, `theorem11a_of_classical_inputs` | conditional on AlgCharW + GeomIdW |

## v9 milestone correspondence (2026-12-09) — WeightedIdConcrete proved
Corpus: 53 compiled modules + 6 audit/inspection modules (59 transcripts); 818 declarations audited (802 LG + 16 third-party IdealRows), 0 with non-standard axioms, no `axiom` declarations. Reproduced on GitHub Actions run 48228936859 (commit 6fdbb68): all 59 transcripts identical to the frozen sandbox transcripts. Lean 4.32.0, Mathlib v4.32.0 (rev 81a5d257). These are author-reported results until independently reviewed; nothing here is certification.

| Manuscript | Lean (namespace DM3LG) | Status |
|---|---|---|
| Thm 1.1(a), weight-generating form for lambda = j·omega_m, j>=1, canonical descent word | `weightedIdConcrete : WeightedIdConcrete` (LGFinal/LGWeightId): `Dword L (eM (j•omegaC)) = wgfMaps j S0` for every `IsDescentWord S0 L` | PROVED, no hypotheses (binder: m only) |
| Thm 1.1(a) algebraic count | `algCharW_proved : AlgCharW` (LGFinal): `aug (Dword L (eM (j•omegaC))) = Nat.card (IndPath j S0)` | PROVED |
| Thm 1.1(a) full statement | `theorem11a_geom_only (H) (hG : GeomIdW H) ... : H S0 j = Nat.card (MonoParityMap j (Dg S0))` | CONDITIONAL on (G1) = `GeomIdW H` only |
| Section 3 proof of Thm 1.1 from (G1)+(LS) | (LS) for lambda = j·omega_m is now the proved `weightedIdConcrete`; (G1) remains the hypothesis `GeomIdW` | (LS): PROVED in weighted form; (G1): NOT PROVED |
| (G1) Demazure-module identity H_kappa(j) = aug(D_L e^{j omega}) | Prop `GeomIdW H` (LGCanonical), not proved (Mathlib has no Schubert varieties / Demazure's theorem) | OPEN, geometric |
| Lemma 2.2 / 2.3 Demazure operators, rank one | `RankOne.D`, `RankOne.demazure_step_of_string_dichotomy`, `Dsimple`, `Dword` (LGDemazure) | PROVED (see DEMAZURE-BRIDGE.md) |
| Prop 3.3 paths <-> maps | `indEquivMono`, `card_ind_eq` (LGLSEquiv), unchanged from v8 | PROVED |
| Non-vacuity of (G1)'s statement | `geomIdW_satisfiable : exists H, GeomIdW H` (LGNonVacuity) | PROVED (shows the hypothesis is satisfiable, not that it is true of Schubert varieties) |

### Canonical descent-word theorem vs general reduced-word independence
* `IsDescentWord S0 L` (LGCanonical) means `wordAct L omegaC = signOfSet S0` and `length L = nu (signOfSet S0)`. The proved theorems quantify over ALL such L, not one chosen word.
* `weighted_all_reduced_minrep` (LGNonVacuity) extends this to every reduced word of the minimal coset representative w (`IsMinRep w (signOfSet S0)`, `(csC m).IsReduced L`, `wordProd L = w`), using `isDescentWord_of_reduced`. This is independence over reduced words OF A MINIMAL COSET REPRESENTATIVE, obtained without Matsumoto's theorem.
* General reduced-word independence for arbitrary Weyl group elements (Matsumoto / Tits) is NOT formalized here and is not claimed. See MATSUMOTO-ATTEMPT.md.

### Not formalized (do not read the table as complete formalization of the manuscript)
(G1); Thm 1.1(b),(c); Thms 1.3-1.5; general Matsumoto; Lemma 3.1(a) identification dim X_mu = ell(w_mu) (geometry); the labelling convention (part q <-> coordinate m-q; node i short iff i+1<m; long node i=m-1) is a formalization choice that should be checked against the manuscript's conventions; `ell` as Coxeter length of the minimal coset representative is a classical fact used, not proved here.
