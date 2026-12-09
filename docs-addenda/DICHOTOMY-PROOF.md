# Crystal-string dichotomy: what is proved, what is not (addendum to v8 and long-root addendum)

Proved in Lean (compiled, standard axioms): 
* LGWalk.lean: walk model (segments with height step d, reflection r, d(r x) = -d x), relation FStep = Littelmann's f_alpha (reflect [t0,t1), t0 last minimum, t1 at min+2).
  hgt_reflect, fstep_hgt_le (heights never increase), fstep_change, fstep_flip_of_pos, first_segment, first_segment_const:
  along any FStep-chain, for ANY length N=2j and any rank, the first segment is constant from step 1 on.
  Argument: a change at step k forces the height profile of p_{k-1} to be strictly positive on (0,N]; heights decrease along the chain, so p_0 is also positive, hence p_0 -> p_1 already reflects segment 1, making its first step negative, which contradicts positivity of p_{k-1} at t=1 when k>=2.
* LGWalkDichotomy.lean: dichotomy_of_first_segment; string_family_recursion: for FStep-strings through tops mu_x with L_x = <mu_x, alpha^vee>, if membership in P' is decided by the first segment and every top is in P', then sum of full string characters = D_alpha(char P' on the strings).
* LGShapes.lean: Cont (containment of strict partitions via part counts), lifting (corner removal), parity_one (equal number of parts forces 1 in the smaller shape), top_step_nonneg.
* (earlier addendum) LGStringDefect.lean: rank-one string lemma.

Checked computationally only (73 covers, m<=4): P(S0') = {p in P(S0) : first segment in Omega(S0')}; every top has nonnegative first step; admissible pairs (2u-1,2u) have equal number of parts.

NOT proved (the remaining gap, in order): (1) Lean definition of admissible chains and the bijection with MonoParityMap, with level shapes; (2) the explicit f_alpha is a function on admissible chains satisfying FStep and preserves admissibility (Littelmann Lemma 3 content: no Lean proof); (3) e_alpha, f_alpha are mutually inverse and the strings through tops have length exactly <wt top, alpha^vee> (so strings partition P(S0)); (4) instantiation of top_step_nonneg (short node: heights even; long node: pair parity via parity_one) and of lifting to give Q(top first segment); (5) weight shift -alpha per f step. Items 1-5 are required before WeightedIdConcrete can be removed; AlgCharW and GeomIdW are unchanged.
Literature: the classical crystal statements used above (Littelmann Def 2-3, Lemma 3) were read in Littelmann's lecture notes; the Demazure-recursion theorem itself was NOT read verbatim (not used in the proofs above; the dichotomy is derived independently).
