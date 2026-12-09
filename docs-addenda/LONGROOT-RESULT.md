# Long-root cancellation: result of this session (addendum to frozen v8; v8 untouched)

Checked = Lean (LGStringDefect.lean, standard axioms) or exhaustive script (crystal_string_probe.py, m<=3/4, j<=3/2). Not a proof for arbitrary j.

Literature actually read (verbatim portions only): Littelmann lecture notes (cambridge.pdf) Sec.1 Defs 2-3, Lemma 3, Thm 1(b) proof (sign-reversing involution via e/f); Lecouvey math/0201041 Sec.2.1-2.3 and Nakashima RIMS 765 Sec.3.1-3.5 (KN type C signature rule, no parity condition for j*omega_m).
NOT read: Littelmann Annals 1995 original, LS-path/Demazure-recursion statement (Sec.3-8 of notes), Kashiwara Duke 1993/1994, Kashiwara-Nakashima J.Algebra original.

1. Model identification (checked, m<=3, j<=3). Map G -> path p(G) with segment v = shape of level ideal L_v, displacement sigma_v/2.
   Injective, weight-preserving, closed under Littelmann e_alpha,f_alpha (Defs 2-3), and the coloured crystal is isomorphic (f and e) to the connected
   component of the word crystal of (1..m)^j under the Lecouvey/Nakashima signature rule (sizes 5,14,30 for m=2; 14,84,330 for m=3).
2. Demazure recursion P(S0)=U_n f_alpha^n P(S0') holds on all 73 covers tested (all nodes, m<=4).
3. n <-> nbar: f_{alpha_n} reflects a run (t0,t1] of consecutive segments by s_{alpha_n} = sign flip of the last coordinate (n<->nbar) on every segment of the run.
   A run has >=2 half-step segments, hence the even (2,4,6) diagonal changes.
4. Cancellation (checked): the defect family is net zero in every bucket (alpha-string, depth), 73/73 covers incl. all 44 failing classes (j=2,3).
   So the pairing exists; it pairs -(G',k) with +f_alpha^k G'. It is NOT fibre-preserving: in the 44 failing classes 74 of 130 crystal-paired partners lie outside the fibre of G'.
   Eliminated candidate: "pair within the restriction fibre of the same G'" (also one-box matching) - false.
5. Dichotomy (checked, all strings): P(S0') meets each alpha-string of P(S0) in {top} only (946) or the whole string (1341); never another pattern.
   Underlying observation (checked): along every alpha-string the first segment sigma_1 is constant or changes exactly once, at step 1.
   Since P(S0') = {p : sigma_1 in Omega(S0')}, the dichotomy would follow from this plus the Bruhat lifting property. NOT proved for arbitrary j.
6. Lean (compiled): RankOne.demazure_step_of_string_dichotomy: for strings (mu_x, L_x = <mu_x,alpha^vee>) and any "full" predicate,
   sum_x strChar = D( sum_x sum_k [k=0 or full x] e^{mu_x-k alpha} ). With sA_strChar, D_top, D_strChar, D_dichotomy.
   Remaining open: prove the first-segment lemma / dichotomy for P(S0') inside P(S0), and the bijection G <-> path in Lean; then WeightedIdConcrete follows string by string.
