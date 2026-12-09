"""Finite computational evidence (NOT a proof) for the FULL weighted identity
   D_{w_mu} e^{j omega}  =  sum over admissible maps G of e^{wt(G)}      (type C_m, m<=4, j<=3).
Weight of G (transport of the LS endpoint weight  sum_i (a_i-a_{i-1}) j tau_i  to the parity-map model):
   level sets L_v = {x : G(x) <= 2j - v}  (v = 1..2j)  are shifted diagrams S(v);
   wt(G)_i = j - #{ v : part (m-i) occurs as a row length of S(v) }      (i = 0..m-1, original labelling).
Reuses the Demazure operators of demazure_vs_maps.py (exact, on monomials)."""
import os, itertools
from collections import defaultdict
import importlib.util, sys
spec = importlib.util.spec_from_file_location("dm", os.path.join(os.path.dirname(os.path.abspath(__file__)), "demazure_vs_maps_lib.py"))
dm = importlib.util.module_from_spec(spec); spec.loader.exec_module(dm)

def all_maps(boxes, j):
    boxes = sorted(boxes, key=lambda x: (x[0]+x[1], x))
    val = {}
    out = []
    def rec(idx):
        if idx == len(boxes):
            out.append(dict(val)); return
        a, b = boxes[idx]
        lo = 0
        for (c, d), v in val.items():
            if c <= a and d <= b: lo = max(lo, v)
        for v in range(lo, 2*j+1):
            if a == b and v % 2: continue
            val[(a, b)] = v
            rec(idx+1)
            del val[(a, b)]
    rec(0)
    return out

def parts_of(boxset):
    rows = defaultdict(int)
    for (a, b) in boxset: rows[a] += 1
    return set(rows.values())

def weight(G, boxes, j, m):
    w = [j]*m
    for v in range(1, 2*j+1):
        L = [x for x in boxes if G[x] <= 2*j - v]
        for p in parts_of(L):
            w[m-p] -= 1          # part p <-> coordinate i = m-p
    return tuple(w)

bad = 0; rows = 0
for m in range(1, 5):
    for signs in itertools.product([1, -1], repeat=m):
        kappa = sorted([m-i for i in range(m) if signs[i] == -1], reverse=True)
        boxes = dm.diagram(kappa)
        for j in range(0, 4 if m < 4 else 3):
            lhs = dm.Dw_char(signs, j, m)
            rhs = defaultdict(int)
            for G in all_maps(boxes, j):
                rhs[weight(G, boxes, j, m)] += 1
            rhs = {k: v for k, v in rhs.items() if v}
            rows += 1
            if lhs != rhs:
                bad += 1; print("MISMATCH", m, signs, kappa, j, dict(list(lhs.items())[:3]), dict(list(rhs.items())[:3]))
print(f"weighted identity compared on {rows} cases (m<=4), mismatches: {bad}")
