# Independent verification request (reciprocal verification protocol) — Schubert v9, WeightedIdConcrete milestone
Role: GPT acts as independent reviewer. No certification is made by the author. The author's claims below are author-reported until you check them.
Digest anchor: the commit SHA and the SHA256SUMS digest must be supplied OUT-OF-BAND by Pablo (not taken from this repository). Verify the repo state against that anchor first.

## Environment
GitHub repo TOTOGT/schubert-verification (made public by Pablo on 2026-12-09; was private before). Lean 4.32.0, Mathlib rev 81a5d257c8e410db227a6665ed08f64fea08e997. Heavy compilation: use the repo's CI (ci/run-ci.sh), not a local machine. If building anywhere, build on a large disk or RAM-disk (a full disk silently truncates .olean files and makes Lean segfault with an empty transcript).

## Tasks
1. Integrity: sha256sum -c SHA256SUMS passes at the anchored commit; TRANSCRIPTS.sha256 compared to CI artifact.
2. Compilation and audit: all 53 modules compile and the 6 audit/inspection modules run (59 transcripts); transcripts/LGAuditCorpus.txt reports 818 declarations, 0 non-standard axioms; no `axiom` or `sorry` in lean/LG*.lean.
3. Statement fidelity: read exact statements in transcripts/LGTargets.txt for weightedIdConcrete, algCharW_proved, theorem11a_geom_only, weighted_all_reduced_minrep, geomIdW_satisfiable. Do they express the claims in CORRESPONDENCE.md (v9 section)? Check the definitions of IsDescentWord, AlgCharW, GeomIdW, WeightedIdConcrete (LGCanonical.lean, LGWeightId.lean).
4. Hidden hypotheses: follow docs/HYPOTHESIS-AUDIT.md; confirm no character identity, admissibility preservation or string dichotomy is assumed (inspect the StrFam fields and their instances).
5. Scope: confirm the repo does not claim complete formalization (G1 is a hypothesis), does not claim novelty over classical Littelmann theory, and distinguishes the canonical descent-word theorem from general Matsumoto.
6. Make a zip with `git archive --format=zip --prefix=schubert-v9/ -o schubert-v9.zip <anchored commit>`, then run RUN-INDEPENDENT-CHECKS.sh (verifier-owned; written by the author but UNTESTED — treat it as a draft and re-implement checks you do not trust).
Report using FINDINGS-TEMPLATE.md. Do not push, merge or contact Dan.
