# Schubert verification: a Lean 4 formalization corpus

**Strict reciprocity for Schubert varieties in the Lagrangian Grassmannian: Lean 4 development accompanying Dan Hawkley's manuscript** · maintained by dm3-lab (G6 LLC)

> **Status: preliminary, awaiting independent review.** Nothing here is certified. This repository is not part of the manuscript author's own repository, and nothing has been published, merged upstream or submitted for review. The manuscript is **not** completely formalized: one geometric identity, (G1), remains a hypothesis.

## What has been proved in Lean

For the Lagrangian Grassmannian (type C_m) and weights lambda = j·omega_m, j >= 1, the Demazure operator word applied to e^{j·omega} equals the weighted generating function of monotone parity maps on the shifted diagram, for every canonical descent word.

| Lean theorem | Statement (informal) | Hypotheses |
|---|---|---|
| `weightedIdConcrete` | Demazure character = weighted generating function of monotone parity maps | none (only `m`) |
| `algCharW_proved` | the augmentation of that character equals the number of LS-type paths | none |
| `theorem11a_geom_only` | Theorem 1.1(a): `H S0 j = Nat.card (MonoParityMap j (Dg S0))` | only `GeomIdW H`, i.e. (G1) |
| `weighted_all_reduced_minrep` | the identity holds for every reduced word of the minimal coset representative (no Matsumoto needed) | none |
| `geomIdW_satisfiable` | the hypothesis `GeomIdW` is satisfiable (non-vacuity) | none |

All results use only the standard axioms `propext`, `Classical.choice`, `Quot.sound`. The audit covers **818 user declarations** (802 in the project modules, 16 in the third-party file) with no non-standard axioms, no `axiom` declarations and no `sorry`.

## What is not proved (read this before citing anything)

* **(G1)**, the geometric Demazure-module identity H_kappa(j) = aug(D_L e^{j·omega}), is a hypothesis (`GeomIdW`). Mathlib currently has neither Schubert varieties nor Demazure's theorem.
* Theorem 1.1(b),(c) and Theorems 1.3 to 1.5 of the manuscript are not formalized.
* General reduced-word independence (Matsumoto's theorem) for arbitrary Weyl group elements is not formalized; only the minimal-coset-representative case is.
* Labelling conventions (part q <-> coordinate m-q; short nodes i+1<m; long node m-1) and the use of `ell` as the Coxeter length of the minimal coset representative are formalization choices to be checked against the manuscript.
* **No novelty claim** is made over classical Littelmann path-model and Demazure-character theory. A literature review has not been done, and several sources were only partially read (see `docs/REPORT-FOR-DAN.md`, section 3).
* Whether the Lean statements faithfully express the manuscript's Theorem 1.1(a) has not been independently verified.

## Evidence

* Continuous integration (GitHub Actions) performs a clean build from the pinned toolchain (Lean 4.32.0, Mathlib v4.32.0, rev `81a5d257`), enforces the source integrity manifest (`SHA256SUMS`), compares every transcript with the frozen digests (`TRANSCRIPTS.sha256`), and prints the audit, axiom and dependency reports into the run summary.
* Exact theorem statements, binder lists and transitive dependency closures: `transcripts/LGTargets.txt`. Declaration inventory and axiom audit: `transcripts/LGAuditCorpus.txt`.
* Manuscript-to-Lean correspondence: `CORRESPONDENCE.md` (v9 section). Hypothesis audit: `docs/HYPOTHESIS-AUDIT.md`.

## Reproducing

Heavy compilation is intended to run on CI (`.github/workflows/ci.yml`, `ci/run-ci.sh`). To build elsewhere, use Lean 4.32.0 with the pinned Mathlib (`ci/lake-manifest.json`) and run `bash ./build.sh` with `LEAN` and `LEAN_PATH` set. Build on a disk or RAM disk with several GB free: a full disk silently truncates `.olean` files and makes Lean crash with an empty transcript.

## Layout

* `lean/`: the 53 compiled modules (build order in `build.sh`) and 6 audit/inspection modules.
* `transcripts/`: compiler output for every module; `SHA256SUMS` / `TRANSCRIPTS.sha256`: integrity manifests.
* `docs/`, `CORRESPONDENCE.md`, `DEMAZURE-BRIDGE.md`, `MATSUMOTO-ATTEMPT.md`, `HECKE-NOTE.md`: mathematical documentation (the Matsumoto note records an attempt, not a result).
* `docs-addenda/`: long-root and dichotomy write-ups. `evidence/`: finite computational checks.
* `gpt-verification-package-v9/`: materials for independent review under a reciprocal verification protocol.
* `opus-research-note-flux-residual/`: a separate research note, not part of the milestone claim.

## Independent review

Reviewers are invited to check: (1) the exact statements of the theorems above against the manuscript, (2) that no definition encodes its own conclusion (see `docs/HYPOTHESIS-AUDIT.md`), (3) the items stated but not derived in `CORRESPONDENCE.md`, and (4) the axiom audit. Findings can be reported as GitHub issues.

## Third-party material and licence

`third-party-unchanged/IdealRows.lean` is Dan Hawkley's file, included unchanged for the build; its redistribution terms are being confirmed with the author. No licence is currently granted for the rest of this repository; all rights reserved pending a decision.
