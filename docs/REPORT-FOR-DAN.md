# Report for Dan Hawkley: WeightedIdConcrete milestone (draft, not sent)
From: Pablo Nogueira Grossi / dm3-lab. Status: DRAFT. Nothing has been sent, pushed upstream, published or certified. Your repository is untouched. Your IdealRows.lean is reused unchanged (sha256 3302b961...3c68).

## 1. What was proved (author-reported, awaiting independent review)
For the Lagrangian Grassmannian (type C_m), lambda = j*omega_m, j>=1: for every canonical descent word L of the coset of S0, D_L e^{j omega} equals the weighted generating function of monotone parity maps on the shifted diagram (Lean: weightedIdConcrete, no hypotheses). Consequently aug(D_L e^{j omega}) = #IndPath = #MonoParityMap (algCharW_proved). Your Theorem 1.1(a) then follows from (G1) alone (theorem11a_geom_only). The statement extends to every reduced word of the minimal coset representative (weighted_all_reduced_minrep) without Matsumoto.
Exact statements, binder telescopes and dependency closures: transcripts/LGTargets.txt. Mapping to your manuscript: CORRESPONDENCE.md (v9 section). Hypothesis audit: docs/HYPOTHESIS-AUDIT.md.

## 2. Proof architecture (one paragraph per layer)
(a) Demazure operators on AddMonoidAlgebra Z (Lat m): D, Dsimple, Dword, rank-one step lemma RankOne.demazure_step_of_string_dichotomy (LGDemazure). (b) A generic string-family recursion (StrFam: tops, sum_strings, recursion) turning a per-node top-only/full-string dichotomy into the Demazure step. (c) Unit-walk model with last/first-minimum root operators (LGUnitWalk, LGUnitString, LGWalkDichotomy); first-segment lemma gives the dichotomy. (d) Concrete admissible-chain model chainX/Adm (parts, containment, parity) with short- and long-node steps (LGChain*, LGChainShort, LGChainLong*). (e) Bridge from MonoParityMap j (Dg S0) to chainX (prS S0) (2j) via shapes and sign vectors (LGBridge1-8). (f) Induction over IsDescentWord gives descent_chain, then weightedIdConcrete (LGFinal).

## 3. Sources and what was and was not read (honest account)
Littelmann's notes Sec. 1, Lecouvey Sec. 2 and Nakashima Sec. 3 were read only partially. Kashiwara's crystal papers and Littelmann's Annals paper were NOT read. The string dichotomy and the concrete chain model were derived independently in this project, not copied from a source. NO novelty claim is made over classical Littelmann path-model / Demazure-character theory; a literature review has not been done. The result may well be a known statement re-proved in a different (formalization-friendly) model.

## 4. Reproducibility
* Repo TOTOGT/schubert-verification (public as of 2026-12-09, at Pablo's choice; it was private earlier; it includes your IdealRows.lean unchanged, see note in section 6); CI run https://github.com/TOTOGT/schubert-verification/actions/runs/48228936859 (commit 6fdbb68, success, 12m22s): clean build of 53 modules plus 6 audit/inspection modules, audit gate (818 declarations, 0 non-standard axioms), integrity gate (SHA256SUMS enforced), transcripts identical to the frozen sandbox transcripts.
* Toolchain: Lean 4.32.0, Mathlib v4.32.0 (rev 81a5d257...). NOT your pin (v4.34.1 / d13f23b); replay on your pin has not been done and may need porting.
* Key file hashes (first 16 hex): LGFinal.lean 61583451c7ab089b; LGWeightId.lean dea93d6067cf33bc; LGCanonical.lean 940a2c40b21245e6; LGNonVacuity.lean 6513eb4ae7e3e530; LGAuditCorpus.txt 7da80f1082ea6b70; LGTargets.txt 8ccc89ebecacce7e. Full manifest: SHA256SUMS.

## 5. Remaining dependencies (what is NOT proved)
* (G1) the geometric Demazure-module identity H_kappa(j) = aug(D_L e^{j omega}) is a hypothesis (GeomIdW); Mathlib lacks Schubert varieties and Demazure's theorem.
* Theorem 1.1(b),(c) and Theorems 1.3-1.5 are not formalized.
* General reduced-word independence (Matsumoto) is not formalized; only the minimal-coset-representative case is.
* Conventions to check against your manuscript: labelling (part q <-> coordinate m-q; short nodes i+1<m, long node m-1), and ell = Coxeter length of the minimal coset representative (classical, used not proved).
The manuscript is NOT completely formalized while (G1) is a hypothesis.

## 6. Requested of you (only if you wish)
Independent reciprocal verification under the agreed protocol: review the statements (fidelity to Theorem 1.1(a)), the conventions in section 5, and the (G1) boundary. Nothing is to be published, merged or cited until that review is done.

Note on your file: third-party-unchanged/IdealRows.lean is your file (LG-005C, namespace RltLg.IdealRows), included unchanged and unlicensed in a repository that is now public. Tell Pablo if you want it removed, replaced by a pointer to your repository, or covered by an explicit licence; the build can fetch it from your repository instead.
