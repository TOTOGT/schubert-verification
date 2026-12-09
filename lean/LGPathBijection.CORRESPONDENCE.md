# LGPathBijection — Prop 3.3 combinatorial core (scratch; not in Dan's repo; nothing pushed/sent)
Toolchain: Lean 4.32.0 + its Mathlib (NOT Dan's pin v4.34.1/d13f23b → pinned replay BLOCKED).
Status: compiled, exit 0, no sorry, axioms = propext, Classical.choice, Quot.sound only (pathEquiv, ofMap_toMap, depth_ofMap, depth_even, edge_*; see transcript).

| Manuscript | Lean |
|---|---|
| LS-path data of shape jω_m, admissible per Lemma 3.2 (strictly nested ideals τ_i, 2j·a_i∈ℤ, no diagonal box removed at odd 2j·a_i) | `LSPath j D` (a_i = v_i/2j; `cut_value_iff` shows the rational condition is exactly v∈{1..2j}) |
| G (or g) : P_κ→{0..2j}, even on diagonal | `ParityMap j D` (order-reversing, superlevel sets are ideals); `MonoParityMap` (order-preserving, as stated in Thm 1.1(a)) |
| Prop 3.3 bijection | `pathEquiv` (explicit: `LSPath.toMap` = depth, `ofMap` = cuts at positive attained values ∪ {2j}, τ_v={x | v≤g x}); `pathEquivMono` = composed with g↦2j−g (`flipEquiv`) |
| order ideal / strict nesting / endpoint / diagonal parity / admissibility | `ofMap` fields `nested`, `terminal`, `parity`; `LSPath.depth_anti`, `depth_even` |
| inverse identities | `depth_ofMap`, `ofMap_toMap` |
| j=0 | `lsPath_zero_empty` + `parityMap_zero_unique` (trivial path counted separately) |
| edge cases | `edge_const_zero`, `edge_const_top`, `edge_const_mid` (map missing 2j), `edge_empty_poset` |

NOT formalized: Lemma 3.1 (type C bonds), Lemma 3.2 (path admissibility ⇔ LSPath fields), G1, LS, identification with geometric Hilbert polynomial. LSPath is the definitional input standing in for Lemma 3.2; this is a combinatorial bijection only.
