# The Algebra of Constructive Zero: Flux, Residual and Exact Cancellation (module note, draft)

Status: research note. Everything labelled "checked" is a Lean 4 theorem in `lean/LGSigned.lean` / `lean/LGDefect.lean`
(standard axioms only: propext, Classical.choice, Quot.sound). The generic theorem is elementary; no novelty is claimed.

## Setting
A signed family over a finite index type ι: signs σ(x) ∈ {±1}, weights w(x) in an additive group Λ
(`LGSigned.SignedContribs`). Define
- flux F = Σ|σ(x)| = |ι|  (`SignedContribs.flux`, `flux_eq_card`)
- residual R = Σ σ(x) e^{w(x)} in ℤ[Λ]  (`SignedContribs.residual`), with coefficients `net`, `coeff_residual`.

## Checked equivalences (generic, no Schubert content)
R = 0 ⟺ every weight has net 0 (`residual_eq_zero_iff`) ⟺ equal positive/negative multiplicities per weight
(`residual_eq_zero_iff_counts`) ⟺ a weight-preserving pairing of positive with negative indices (`Paired`,
`residual_eq_zero_iff_paired`) ⟺ a sign-reversing weight-preserving involution (`HasInvolution`,
`residual_eq_zero_of_involution`, `hasInvolution_of_paired`).
Consequence: zero residual does not imply zero flux. Flux counts what was generated; the residual counts what survives.
Cancellation is exactly an exhibited pairing; non-cancellation is a nonzero `net`.

## Schubert instantiation (`LGDefect.lean`)
The Demazure-step defect E = W(S0) − D_i W(S0') is the residual of an explicit signed family (`defectContribs`,
`charDefect`, `defect_eq_residual`): +1 per admissible map G∈M(S0); −sgn per position of the Demazure string of each G'∈M(S0').
`defect_flux` gives its flux; `charDefect_eq_zero_iff_paired` reduces vanishing of the defect to an explicit pairing;
`demazure_step_of_involution` turns a supplied involution into the Demazure step identity.

## Not claimed
- The generic theorem does not establish Schubert cancellation: the involution for the Schubert family is NOT constructed.
  Computationally, a one-box-difference matching works in 236/280 weight classes; the 44 failures are all at the long node
  with diagonal boxes raised by even amounts (2,4,6); optimal pairings differ in two diagonal boxes
  (`evidence/oneBox_failures.txt`). Those are leads, not proofs.
- No physical, geometric or other applications are claimed. `WeightedIdConcrete`, `AlgCharW`, `GeomIdW` remain open hypotheses.
- Not claimed that the framing is new; it repackages signed-sum / sign-reversing-involution arguments.
