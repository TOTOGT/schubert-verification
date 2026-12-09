# DM3-lab Schubert project: formalization corpus (scratch, for independent GPT review)
Not part of Dan Hawkley's repository. Nothing pushed or sent. Read CORRESPONDENCE.md, then DEMAZURE-BRIDGE.md.
Reproduce: `LEAN=<lean 4.32.0> LEAN_PATH=<Mathlib oleans> ./build.sh` (writes transcripts/). Modules (in order): IdealRows (Dan, unchanged), LGPathBijection, LGTypeC, LGRows, LGAdmissible, LGLowerSets, LGLSEquiv, LGConditional, LGAudit.
Reviewer checks requested: (1) statements of `lemma31`, `lemma32`, `IndPath`, `indEquivMono`, `cov_iff`; (2) that no definition encodes the desired conclusion (parity appears only in `LSPath`, `lemma32` is derived from `lemma31`); (3) the stated-not-derived items in CORRESPONDENCE.md; (4) axiom audit.
