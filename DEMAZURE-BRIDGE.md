# Demazure bridge: what is algebra, what is geometry, what blocks formalization

Date 2026-12-08. Nothing here is certified; GPT review requested.

## Layers (kept separate)
1. **Unconditional combinatorics (done).** Lemma 3.1, Lemma 3.2, Prop 3.3 and the paths ↔ maps bijection (this corpus). Output: #LS paths = #{order-preserving G : P_κ→{0..2j}, even on diagonal} for every j ≥ 1.
2. **Algebraic character identity (LS)** — Littelmann: D_w(e^λ) = Σ_π e^{π(1)} over LS paths of shape λ with initial direction ≤ w. Pure algebra/combinatorics (Laurent polynomials, Demazure operators D_i f=(f−e^{−α_i}s_i f)/(1−e^{−α_i}), Bruhat order, LS paths). Not in Mathlib; in principle formalizable but it is a substantial theorem (Littelmann's path-model proof uses root operators/Lakshmibai–Seshadri chain theory; alternatives: verify D_w(e^{jω}) directly as a sum over maps by induction on the Demazure recursion of Section 4 — an open research-level formalization task).
3. **Geometric identification (G1)** — H^0(X_w,L_λ)^* has character D_w(e^λ), higher cohomology vanishes; hence the Hilbert function h^0(X_κ,O(j)) = dim of the Demazure module = (sum of coefficients of D_w e^{jω}). Needs Schubert varieties in G/P, line bundles, sheaf cohomology, Frobenius splitting or Kempf vanishing/Demazure's theorem. Mathlib: schemes, projective spectrum, root systems, Lie algebras exist, but no Demazure operators, LS paths, Schubert varieties, flag varieties, Borel–Weil (grep of Mathlib sources: no hits). **Genuine blocker; no honest shortcut.**
4. **Polynomial extension (Lemma 2.2)** — H_κ(j)=P_w(jω) polynomial in j; needs analytic germs / m-adic filtration; algebraic, formalizable independent of geometry once D_w is defined.

## Logical shape of Theorem 1.1(a)
H_κ(j) [geometric] =_(G1) dim Demazure module =_(LS) #LS paths =_(this corpus, unconditional) #maps. `LGConditional.theorem11a_of_classical_inputs` records exactly this: its hypothesis `hLS` is the conjunction (G1)+(LS) at the level of counts; it is an assumption, not a result.

## Finite computational evidence (not a proof)
`evidence/demazure_vs_maps.py`: explicit Demazure operators on monomials (string formula), w_μ by descent, C_m, m ≤ 4, j ≤ 3 (j ≤ 2 for m=4): 104 cases, dimension of D_{w_μ}e^{jω} equals the number of maps in every case (0 mismatches). Control: dropping the diagonal-parity condition breaks 22/28 cases (m ≤ 3, j=1,2), so the test can fail. This is evidence for (LS)+Theorem 1.1(a) in small cases only; it does not touch G1.

## Next feasible steps (no geometry needed)
(a) Define Demazure operators on `AddMonoidAlgebra ℤ (Fin m → ℤ)` by the string formula on monomials, prove the divided-difference identity (so the definition is the manuscript's), define D_{w_μ} by the descent recursion used in the script, and prove D_{w_μ}(e^{jω}) = Σ_{maps} e^{wt(G)} by induction (equivalent to (LS) in type C for λ=jω) — this would remove (LS) but not (G1).
(b) Lemma 2.2/2.3 algebra (polynomiality, anchor H_κ(−1)=0) once (a) exists.
(c) (G1) stays an explicit hypothesis until Mathlib has Schubert varieties/Demazure's theorem.

---
# UPDATE 2026-12-08 (second pass) — compiled results, items 1–8

All Lean items below compile with `#print axioms` ⊆ {propext, Classical.choice, Quot.sound}; per-declaration audit `transcripts/LGAuditAll.txt` (every declaration of LGDemazure, LGDescent, LGPoly, LGPolyBridge, LGBraidField, LGBraid, LGBraidC, LGCoxeter, LGZeroHecke, LGCharacter). No sorry, no added axioms, upstream files unchanged. Nothing is certified.

## 1. Finite-difference polynomiality (LGPoly, LGPolyBridge) — alternative proof
`hilbert_poly`: for every word L, j ↦ aug(D_L e^{jω}) is a rational polynomial of degree ≤ |L| on ℤ; `hilbert_poly_anchor`: value −1 is 0 for words ending in the long node. This is an **alternative proof of the algebraic conclusion of Lemma 2.2**, by (d+1)-fold forward differences and a signed string sum. It is **not** a formalization of the manuscript's germ / 𝔪-adic filtration argument (D_i(𝔪^k) ⊆ 𝔪^{k−1}), which remains unformalized.

## 2. Type C braid relations, Coxeter side
Checked: D_iD_j = D_jD_i (nonadjacent), 3-factor braid (ordinary adjacent), 4-factor braid (terminal double bond), via the fraction field (LGBraidField/LGBraid/LGBraidC). Mathlib `CoxeterMatrix.B m` realised as `csC m`; ρ : W → Perm(Lat) built with `CoxeterSystem.lift`; ν(μ) = Coxeter length of minimal representatives of W·ω (`exists_minRep`, `IsMinRep`); right-descent anchor `anchor_all_reduced`: for μ ≠ ω and w a minimal representative, **every** reduced word L of w has D_L e^{−ω} = 0 (independent of the reduced expression).
**OPEN: reduced-word independence of D_w (Matsumoto).** Mathlib has no Matsumoto theorem / exchange condition / Tits sign property (listed as TODO in Mathlib/GroupTheory/Coxeter/Basic.lean; only inversion sequences with nodup are present). Exact missing lemma (E): *if s_i and s_j are both left descents of w then some reduced word of w begins with the alternating word of length m_ij* (needs the exchange condition / geometric sign property ℓ(ws)>ℓ(w) ⇒ wα_s>0 and dihedral parabolic coset decomposition). Not introduced as axiom or hidden hypothesis. Presentation-indexed objects are fine: `H0 m` (0-Hecke monoid on the Coxeter presentation) acts on Lau m, so D_a is well defined for a ∈ H0; identifying H0 with W-indexed D_w is exactly Matsumoto again, so the 0-Hecke route is not a shortcut. Everything proved above that mentions "every reduced word" is stated for all reduced words and is unconditional.

## 3–4. Weighted generating function (LGCharacter)
`wgf wt = Σ e^{wt x}` over any finite family with lattice-valued weight; `aug_wgf`: aug = cardinality. `WeightedId` (Demazure character = wgf over parity maps with the level-set weight) is a **Prop, not proved**. Evidence: `evidence/weighted_char_vs_maps.py`, 104 cases (m ≤ 4), 0 mismatches. Weights are lattice-valued by construction. The manuscript's rational endpoint weight was not transported (not done).

## 5. Root strings / full character identity
Not attempted in Lean beyond the above; only numerical evidence. Open.

## 6. Literature audit (standard monomial theory) — pointers only, no novelty claim
Standard monomial theory (Lakshmibai–Seshadri; Littelmann's LS-path model; Kumar and others on Demazure character formula; Lakshmibai–Littelmann–Magyar for Bott–Samelson varieties; recent Seshadri-stratification work) is the established framework in which the LS character identity lives. Search hits consulted by title only (not read in depth): Magyar "SMT-BS-LLM", Littelmann "cambridge.pdf", arXiv alg-geom/9703020, arXiv 2203.13569, arXiv 2207.08904, Wikipedia "Standard monomial theory". The identity (LS) is therefore expected to be classical; whether the specific parity-map form is stated in the literature is unverified.

## 7. Split hypothesis
`LGCharacter.AlgChar` (aug D_L e^{jω} = #IndPath for minimal rep w of signOfSet S0, any reduced L) and `GeomId H` (H S0 j = aug D_L e^{jω}); `theorem11a_split` derives Theorem 1.1(a) from AlgChar ∧ GeomId and the compiled bijection. `signOfSet` (reversed-index convention) is a stated convention, not proved to match the manuscript's labelling. The original `theorem11a_of_classical_inputs` is unchanged.

## 8. See HECKE-NOTE.md.

---
# UPDATE 2026-12-08 (third pass)

## Concrete weight, LS endpoint equality, integrality (compiled: LGTele, LGWeight, LGEndpoint, LGWeightId)
- `wtMap G i = j − #{v∈[1,2j] : rev i ∈ Sτ(lvlIdeal G v)}` — the formula of `weighted_char_vs_maps.py`, on `MonoParityMap j (Dg S0)`, ℤ-valued (integral by construction; `wtVec`: Lat m).
- `wtMap_eq_wtLS`: equals the gap-weighted sum over the cuts of the LS-parity path (uses the new `tele_sum` bookkeeping lemma).
- `wtMap_eq_endpt`: through `indEquivMono`, equals the **rational LS endpoint weight** `Σ_i (a_i − a_{i−1})·j·τ_i(ω)` of the manuscript's `IndPath` (a_0 = 0, τ(ω)_i = −1 iff rev i ∈ τ). `endpt_integral`: that rational weight is an integer.
- `wgfMaps j S0 = Σ_G e^{wtVec G}`; `aug_wgfMaps` (aug = #maps); `wgfMaps_eq_sum_indPath` (same sum indexed by IndPath).
- `WeightedIdConcrete` (Prop, NOT proved): D_L e^{jω} = wgfMaps j S0 for every canonical descent word L of S0. `algCharW_of_weighted`: it implies the count identity `AlgCharW`.
- Sign-vector labelling: the convention part m−i ↔ element `rev i` agrees with the script and with `rowLen` (row lengths of diag S are {t+1 : t∈S}); `signOfSet` uses the same convention. Agreement with the manuscript's own orbit labelling is the convention stated in `LGLSEquiv`; not independently re-derived.

## Matsumoto-free Theorem 1.1(a) (LGCanonical)
`theorem11a_canonical` takes `AlgCharW` and `GeomIdW` stated along the canonical descent word (exists by `exists_descentWord`), not along all reduced words. Matsumoto is not used. `GeomIdW` is a Prop about an arbitrary function H; it is not a constructed Hilbert polynomial (G1 stays an explicit classical dependency).

## Evidence scripts
`weighted_char_vs_maps.py` compares complete weight→multiplicity dictionaries (104/104); import path fixed (SCH-01), now resolved from `__file__`. `weighted_negative_control.py`: a perturbation preserving total cardinality but altering weights is detected in 63/63 cases having ≥2 distinct weights (true weight: 0 mismatches). `demazure_vs_maps.py` compares dimensions only.

## Inventory (SCH-04)
`LGAuditAll` = the ten-module Demazure/Coxeter/0-Hecke audit (kept). `LGAuditCorpus` = every LG module plus third-party IdealRows, per-module counts, internal names counted but not audited.

## Type C Matsumoto: attempt and obstruction (MATSUMOTO-ATTEMPT.md)
Computational check (m ≤ 4) only; no Lean proof.

## UPDATE (fourth pass): investigation of WeightedIdConcrete — what is established, what is not
Cover step: S0' → S0 adding one box x at node i. Restriction G ↦ G' = G|S0' has fibre = admissible values at x (interval [lo,2j], even if x is diagonal); adding x to level sets moves one part a → a+1 for the T levels where x is added, so fibre weights form an α_i-string of length T starting at wt0(G') (step 1 level per α for off-diagonal x, 2 levels per α for the diagonal/long case).
**Tested and refuted** (cover_fibre_probe.py, m ≤ 4, 3505 pairs (cover, j, G')): the fibre weights equal the Demazure string of length c_i(wt0(G')) in only 1423 cases; 2082 mismatches (e.g. m=2, S0=(−1,−1), i=1, j=1, G' with c = −1, fibre of size 2... ). So the naive per-G' root-string decomposition does NOT hold.
**Found:** d(G') = T(G') − c_i(wt0(G')) is symmetric: counts for d = −6..6: 1,1,24,63,339,613,1423,613,339,63,24,1,1. In the uniform extended-sum convention Σ_{k=0}^{c}, the identity D_i W(S0') = W(S0) is equivalent to Σ_{G'} Σ_{k=c+1}^{T} e^{wt0(G') − kα_i} = 0, i.e. a sign-cancelling pairing on M(S0') (example m=2: weights (1,−1) with c=−1,T=0 cancels (1,1) with c=1,T=0). This is the LS root-operator (Demazure-crystal) structure; no explicit involution on admissible maps was derived or formalized, and no proof of the base case + induction step exists in this corpus. WeightedIdConcrete therefore stays a hypothesis; theorem11a_canonical still takes AlgCharW.

## UPDATE (fifth pass): cancellation mechanism — what the level-word probe shows (no new Lean)
`evidence/cover_levelword_probe.py` (m ≤ 4, 3505 cases). For an admissible map G' on S0' and the cover at node i (growing part a = m−i−1), label each level v = 1..2j by A/B/C/N (a ∈ parts?, a+1 ∈ parts?; for the long node A = part 1 absent, B = part 1 present).
- **Proved by inspection of the definitions and confirmed 3505/3505:** c_i(wt0 G') = #A − #B (i<m−1), (#A − #B)/2 (long node).
- **Confirmed 3505/3505:** fibre length T ≤ (length of the initial A-run)/step, with equality only in 2899/3505. Equality fails (606 cases) because "part a is present in L_v" does not say that the row containing x is the row of length a: the part multiset forgets which row. So the cover step is controlled by the *row-tracked* level sequence, i.e. by the Littelmann root operator acting on the path (S_v)_v, not by part counts. This is the precise reason the naive fibre decomposition fails.
- **Per-weight cancellation:** the defect Σ_{G'} Σ_{k=c+1}^{T} e^{wt0(G') − kα_i} = 0 holds weight-by-weight (it is the verified identity itself, 104/104 cases); this does not supply an explicit involution. Candidate involution (bracket matching of A/B letters, reflecting the unmatched segment) is NOT tested against the row-tracking issue and is NOT claimed.
- Literature reading (Littelmann path model, Kashiwara/Joseph Demazure crystals, Lakshmibai–Seshadri SMT) has NOT been done beyond search-result titles; the needed statement is the Demazure-crystal property B_{s_i w}(λ) = ∪_k f_i^k B_w(λ) with B_w ∩ i-strings initial segments. Nothing here proves it.
- WeightedIdConcrete, AlgCharW remain hypotheses; theorem11a_canonical unchanged.

## Matsumoto, type C: coset-enumeration plan (not formalized)
W' = ⟨s_1,…,s_{m−1}⟩ (type B_{m−1}, stabiliser of ε_1). Representatives of W/W': for ε_{i+1}: r = s_i s_{i−1}⋯s_0 (length i+1); for −ε_{i+1}: s_i⋯s_{m−2} s_{m−1} s_{m−2}⋯s_0 (lengths m+1…2m−1 together with 0): lengths 0..2m−1, Poincaré polynomial ∏(1+q+…+q^{2k−1}). Closure check for ε-reps by hand: s_k·(s_i⋯s_0) = s_i⋯s_0 if k = i; = (s_i⋯s_0)·s_{k+1} for k < i (uses only braid3 and commutation, s_{k+1} ∈ W'); commutes for k > i+1; new representative for k = i+1. The −ε half additionally uses the 4-bond relation at the long node. Formalizing these rewriting identities for general m, the surjection W_{m−1} ↠ W', |W_m| ≤ 2m|W_{m−1}|, faithfulness against the signed-permutation image, the dihedral prefix lemma and connectivity is a multi-hundred-line development not done in this pass.

## UPDATE (sixth pass): flux–residual calculus (LGSigned) and its instantiation (LGDefect) — compiled
**Generic (`LGSigned`, independent of Schubert).** For finite signed (±1) weighted contributions: flux F = Σ|σ| = |ι| (`flux_eq_card`); residual R = Σ σ e^{w} ∈ ℤ[Λ]. Proved: `residual_eq_zero_iff` (net multiplicity 0 at every weight), `residual_eq_zero_iff_counts` (positive and negative multiplicities agree at every weight), `residual_eq_zero_iff_paired` (⟺ weight-preserving bijection positive ↔ negative), `residual_eq_zero_of_involution` (explicit sign-reversing weight-preserving involution ⟹ R = 0), `hasInvolution_of_paired` (converse). Nonzero flux with zero residual is therefore exactly "cancellation within every weight class".
**Instantiation (`LGDefect`).** `charDefect S0 S0' i j := wgfMaps j S0 − D_i (wgfMaps j S0')` (not assumed to vanish) equals the residual of the explicit family: `+1` per admissible map G of S0; `−sgn` per position of the signed Demazure string of each admissible map G' of S0' (`defect_eq_residual`, via `Dm_eq_sum`); its flux is |M(S0)| + Σ_{G'} strLen (`defect_flux`); `charDefect_eq_zero_iff_paired`; conditional `demazure_step_of_involution` (an explicit involution would prove D_i W(S0') = W(S0)). No vanishing is proved.
**Probe (`evidence/cover_cancellation_probe.py`).** After matching fibre index with string position, the leftover terms are tabulated per weight. Matching them by "differ in at most one box" succeeds in 236/280 weight classes (m ≤ 3); the failures need several boxes raised simultaneously, as for a Littelmann root operator reflecting a segment. This is a lead, not an involution; no involution is claimed. The original Littelmann/Kashiwara papers have still not been read in depth.

## Seventh pass (coset start, failures, literature, storage)
- 44 failing one-box weight classes extracted (`evidence/oneBox_failures.txt`): all at the long node, changed boxes diagonal,
  raised by even amounts 2/4/6; optimal pairings change two diagonal boxes. No involution claimed.
- Literature: Littelmann root operators read (defs, Lemma 3, Thm 1(b)); the recursion B(ν)_{s_ατ}=∪f_α^n B(ν)_τ was seen only
  in a summary and is UNVERIFIED; type C jω_m / parity not read; Kashiwara (Duke) NOT read. Root-operator transport not done.
- `lean/LGCosets.lean` (new, not yet in build.sh/corpus audit): sg_sq, sg_comm, sg_braid3, gen_comm, gen_braid3, gen_comm_repE,
  gen_mul_repE_succ, closure_step, gen_mul_repE (s_k r_n = r_n s_{k+1}, k<n). No sorry; standard axioms. Cardinality bound,
  faithfulness, prefix lemma, connectivity still open.
- Repo check (web, not authenticated): TOTOGT/dm3-lab-reciprocal-verification public, one commit d9e6129 on main, 173 files;
  README header still says "(PRIVATE)"; Euler branch unverified.
- Storage: scratch near-full earlier; freed only my own four build temp dirs; large unverified archives left untouched.

## Eighth pass (full rebuild with LGCosets)
- Full clean build rc=0 for all modules; corpus audit: 575 user declarations (559 LG + 16 IdealRows), 0 non-standard axioms,
  451 internal names skipped. LGCosets contributes 21. Milestone chain: 127 → 223 → 490 → 508 → 554 → 575 (author-reported).
- Structure of the 44 failing classes (from oneBox_failures.txt, 71 pairing rows): all occur at m=3 only, S0 = full (all −1),
  long node i=2, new box x=(2,2); the optimal pairings change only diagonal boxes (0,0) and (1,1) (by +2, +4, +6). Larger m was
  not enumerated, so "all failures are m=3" is a statement about the tested range, not a theorem. Lead: a coordinated
  shift along the diagonal chain; no involution is constructed or claimed.

## Ninth pass (reviewer finding SCH-V7-01)
- Fixed: `evidence/cover_cancellation_probe.py` loaded `cover_fibre_probe.py` through a hardcoded absolute path. It now resolves
  the path from the script's own directory. Re-run from a relocated copy (python3 -I, cwd=/): 44 failing classes, 71 rows,
  `oneBox_failures.txt` byte-identical to the shipped one; optimal-pairing box-difference histogram {2: 44, 1: 27}.
- Reviewer-confirmed (not mine to re-state as proof): 236/280 one-box matches; Lean recompilation by the reviewer NOT RUN.
- Unchanged: WeightedIdConcrete, AlgCharW, GeomIdW remain hypotheses; Matsumoto open; no Lean file changed in this pass.
