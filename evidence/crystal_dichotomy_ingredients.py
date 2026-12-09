"""Ingredients of the dichotomy proof (computational evidence, NOT a proof; see LGWalk/LGShapes for the proved parts).
Checks on 73 Bruhat covers (m<=4): (a) P(S0-prime) = {p in P(S0): first segment in Omega(S0-prime)};
(b) every top element (e_alpha p = 0) has a nonnegative first height step; (c) in every admissible path, segments 2u-1 and 2u have equal number of parts.
Usage: python3 crystal_dichotomy_ingredients.py [path to v8 evidence dir]"""
import sys, itertools, os
from collections import defaultdict, Counter
import sys
EV=sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','schubert-pkg','evidence')
src=open(EV+'/weighted_char_vs_maps.py').read().split("bad = 0; rows = 0")[0]
__file__=EV+'/weighted_char_vs_maps.py'
exec(src)
def kap(signs,m): return sorted([m-i for i in range(m) if signs[i]==-1],reverse=True)
def path_of(G,boxes,j,m):
    out=[]
    for v in range(1,2*j+1):
        L=[x for x in boxes if G[x]<=2*j-v]
        s=[1]*m
        for p in parts_of(L): s[m-p]=-1
        out.append(tuple(s))
    return tuple(out)
def step(s,i,m): return s[i]-s[i+1] if i<m-1 else s[m-1]    # doubled h-step
def refl(s,i,m):
    s=list(s)
    if i<m-1: s[i],s[i+1]=s[i+1],s[i]
    else: s[m-1]=-s[m-1]
    return tuple(s)
def H(p,i,m):
    h=[0]
    for s in p: h.append(h[-1]+step(s,i,m))
    return h
def f_op(p,i,m):
    h=H(p,i,m); mn=min(h)
    if h[-1]-mn<2: return None
    t0=max(k for k in range(len(h)) if h[k]==mn)
    t1=min(k for k in range(t0+1,len(h)) if h[k]==mn+2)
    return tuple(refl(s,i,m) if t0<k+1<=t1 else s for k,s in enumerate(p))
def e_op(p,i,m):
    h=H(p,i,m); mn=min(h)
    if mn>-2: return None
    t1=min(k for k in range(len(h)) if h[k]==mn)
    t0=max(k for k in range(t1) if h[k]==mn+2)
    return tuple(refl(s,i,m) if t0<k+1<=t1 else s for k,s in enumerate(p))
def endpt(p,m): return tuple(sum(s[i] for s in p)//1 for i in range(m))  # = 2*weight... see below


import itertools
def top(p,i,m):
    while True:
        q=e_op(p,i,m)
        if q is None: return p
        p=q
ok=Counter()
for m in (2,3,4):
  for signs in itertools.product([1,-1],repeat=m):
    if all(x==1 for x in signs): continue
    for i in range(m):
      if dm.simple_pair(signs,i,m)>=0: continue
      sp=dm.s_i(signs,i,m)
      B=sorted(dm.diagram(kap(signs,m))); Bp=sorted(dm.diagram(kap(sp,m)))
      if not set(Bp)<=set(B) or len(B)-len(Bp)!=1: continue
      for j in range(1,3 if m==4 else 4):
        P=set(path_of(G,B,j,m) for G in all_maps(B,j))
        Pp=set(path_of(G,Bp,j,m) for G in all_maps(Bp,j))
        Om=set(p[0] for p in Pp)   # shapes occurring as first segment of P'
        # (1) P' = {p in P : sigma_1 in Omega'} where Omega' = shapes of ideals in S0'
        Omp=set()
        # all ideal shapes inside S0': collect from all maps' level sets
        for G in all_maps(Bp,j):
            for v in range(1,2*j+1):
                L=[x for x in Bp if G[x]<=2*j-v]; s=[1]*m
                for pp in parts_of(L): s[m-pp]=-1
                Omp.add(tuple(s))
        ok['P_prime = {p: s1 in Omega}']+= (Pp=={p for p in P if p[0] in Omp})
        ok['covers']+=1
        # (2) tops: sigma_1 step
        for p in P:
            if e_op(p,i,m) is None:
                d=step(p[0],i,m)
                ok['top first-step %s %s'%('long' if i==m-1 else 'short', 'neg' if d<0 else 'nonneg')]+=1
        # (3) pairs equal number of neg coords
        ok['pairs eq l']+=all(sum(1 for x in p[2*u] if x==-1)==sum(1 for x in p[2*u+1] if x==-1) for p in P for u in range(j))
print(dict(ok))
