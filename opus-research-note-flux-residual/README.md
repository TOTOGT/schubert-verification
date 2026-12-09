# Flux–Residual: separate Opus research note (preserved, not part of the Schubert milestone claim)

Kept apart from the Dan-facing Schubert corpus on purpose. The v8 note is preserved verbatim
(`FLUX-RESIDUAL-NOTE.v8-verbatim.md`); its Lean sources (`LGSigned`, `LGDefect`) are unchanged copies and still
compile inside the v9 corpus. Evidence scripts for the cancellation leads are copied unchanged.

## Status update, 2026-12-09 (addendum; the verbatim note is NOT edited)
1. The verbatim note says `WeightedIdConcrete` and `AlgCharW` are open hypotheses. As of the v9 milestone they are
   Lean theorems (`DM3LG.weightedIdConcrete`, `DM3LG.algCharW_proved`), proved by a different route
   (admissible chains + Littelmann-type root operators + string-family Demazure recursion), NOT by the
   sign-reversing-involution / defect approach of this note.
2. Consequently the Schubert defect E = W(S0) − D_i W(S0') is now known to vanish (it is the recursion `char_short` /
   `char_long` read through the bijection `wgfMaps_eq_chain`). The explicit involution on the signed family
   (`defectContribs`) was still NOT constructed; the one-box matching leads (236/280 classes, 44 long-node failures)
   are unresolved and not needed for the proof. They remain open questions only.
3. The generic Flux–Residual statements (R = 0 ⟺ weight-preserving pairing ⟺ sign-reversing involution) are elementary
   and unchanged; no novelty is claimed; no application outside this algebra is claimed.
4. Nothing in this folder is certified or independently reviewed.
