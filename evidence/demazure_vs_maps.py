"""Finite computational evidence (NOT a proof): for type C_m, lambda = j*omega_m,
compare dim of the Demazure module  H_kappa(j) = (sum of coefficients of D_{w_mu} e^{j omega})
(computed with the explicit Demazure operators on monomials)
with N_kappa(j) = #{order-preserving G : P_kappa -> {0..2j}, even on diagonal boxes}
(manuscript Theorem 1.1(a)).  Original labelling of the manuscript (eps_1..eps_m, alpha_m = 2 eps_m)."""
import os, itertools, sys
from functools import lru_cache
from collections import defaultdict

def demazure_i(f, i, m):
    out = defaultdict(int)
    for mu, c in f.items():
        if i < m-1:
            n = mu[i]-mu[i+1]
            alpha = tuple((1 if t==i else -1 if t==i+1 else 0) for t in range(m))
        else:
            n = mu[m-1]
            alpha = tuple((2 if t==m-1 else 0) for t in range(m))
        if n >= 0:
            for k in range(n+1):
                out[tuple(mu[t]-k*alpha[t] for t in range(m))] += c
        elif n == -1:
            pass
        else:
            for k in range(1, -n):
                out[tuple(mu[t]+k*alpha[t] for t in range(m))] -= c
    return {k:v for k,v in out.items() if v}

def simple_pair(mu, i, m):
    return mu[i]-mu[i+1] if i < m-1 else mu[m-1]

def s_i(mu, i, m):
    mu = list(mu)
    if i < m-1: mu[i], mu[i+1] = mu[i+1], mu[i]
    else: mu[m-1] = -mu[m-1]
    return tuple(mu)

def Dw_char(mu, j, m):
    """D_{w_mu} e^{j omega}, w_mu minimal with w_mu omega = mu (mu a sign vector)."""
    @lru_cache(None)
    def go(mu):
        if all(x == 1 for x in mu):
            return {tuple([j]*m): 1}
        for i in range(m):
            if simple_pair(mu, i, m) < 0:
                return demazure_i(go(s_i(mu, i, m)), i, m)
        raise RuntimeError
    return go(mu)

def diagram(kappa):  # kappa strictly decreasing list of parts
    return [(a, b) for a, k in enumerate(kappa) for b in range(a, a+k)]

def count_maps(boxes, j):
    # order-preserving (monotone for product order), values 0..2j, even on diagonal
    boxes = sorted(boxes, key=lambda x: (x[0]+x[1], x))
    val = {}
    def rec(idx):
        if idx == len(boxes): return 1
        a, b = boxes[idx]
        lo = 0
        for (c, d), v in val.items():
            if c <= a and d <= b: lo = max(lo, v)
        tot = 0
        for v in range(lo, 2*j+1):
            if a == b and v % 2: continue
            val[(a, b)] = v
            tot += rec(idx+1)
            del val[(a, b)]
        return tot
    return rec(0)

bad = 0; rows = 0
for m in range(1, 5):
    for signs in itertools.product([1, -1], repeat=m):
        kappa = sorted([m-i for i in range(m) if signs[i] == -1], reverse=True)  # m-i+1 with 1-indexed i
        for j in range(0, 4 if m < 4 else 3):
            H = sum(Dw_char(signs, j, m).values())
            N = count_maps(diagram(kappa), j)
            rows += 1
            if H != N:
                bad += 1; print("MISMATCH", m, signs, kappa, j, H, N)
print(f"compared {rows} cases (m<=4), mismatches: {bad}")
