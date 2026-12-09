"""Cover-fibre probe (investigation record, NOT a proof).
For each Bruhat cover S0' -> S0 (one box x added, node i), compares for every admissible map G' on S0' the fibre
of extensions to x (weights by the explicit level-set formula) with the Demazure string of length c_i(wt0(G')).
Result: per-G' string identity FAILS (see output); T-c is symmetric about 0 (cancellation structure)."""
import itertools, os, sys, importlib.util
from collections import defaultdict
import os
base=os.path.dirname(os.path.abspath(__file__))+'/'
def load(name,f):
    spec=importlib.util.spec_from_file_location(name,base+f); mod=importlib.util.module_from_spec(spec); spec.loader.exec_module(mod); return mod
dm=load('dm','demazure_vs_maps_lib.py')
src=open(base+'weighted_char_vs_maps.py').read().split("bad = 0; rows = 0")[0]
ns={}
exec(src,{'__file__':base+'weighted_char_vs_maps.py'},ns) if False else None
# reuse functions
__file__=base+'weighted_char_vs_maps.py'
exec(src,globals())
def kap(signs,m): return sorted([m-i for i in range(m) if signs[i]==-1],reverse=True)
def cpair(w,i,m): return w[i]-w[i+1] if i<m-1 else w[m-1]
def alpha(i,m): return tuple((1 if t==i else -1 if t==i+1 else 0) for t in range(m)) if i<m-1 else tuple(2 if t==m-1 else 0 for t in range(m))
stats=defaultdict(int); bad=[]
for m in range(1,5):
  for signs in itertools.product([1,-1],repeat=m):
    if all(x==1 for x in signs): continue
    for i in range(m):
      if dm.simple_pair(signs,i,m)>=0: continue
      sp=dm.s_i(signs,i,m)
      B=set(dm.diagram(kap(signs,m))); Bp=set(dm.diagram(kap(sp,m)))
      if not Bp<=B or len(B-Bp)!=1: stats['notcover']+=1; continue
      x=list(B-Bp)[0]
      for j in range(1,3 if m==4 else 4):
        Mp=all_maps(sorted(Bp),j); M=all_maps(sorted(B),j)
        fib=defaultdict(list)
        for G in M:
          Gp={b:v for b,v in G.items() if b!=x}
          fib[tuple(sorted(Gp.items()))].append(G)
        for Gp in Mp:
          key=tuple(sorted(Gp.items()))
          w0=weight(Gp,sorted(Bp),j,m)
          c=cpair(w0,i,m)
          F=fib[key]
          # weights of fibre
          ws=sorted(weight(G,sorted(B),j,m) for G in F)
          expect=sorted(tuple(w0[t]-k*alpha(i,m)[t] for t in range(m)) for k in range(c+1)) if c>=0 else None
          stats['total']+=1
          if expect is not None and ws==expect: stats['string_match']+=1
          else:
            stats['mismatch']+=1
            if len(bad)<6: bad.append((m,signs,i,j,x,c,len(F),w0))
print(dict(stats)); 
for b in bad: print(b)

# refined statistics: T (fibre steps), c, and U=T-c
from collections import Counter
cnt=Counter(); neg=0; tot=0
for m in range(1,5):
  for signs in itertools.product([1,-1],repeat=m):
    if all(x==1 for x in signs): continue
    for i in range(m):
      if dm.simple_pair(signs,i,m)>=0: continue
      sp=dm.s_i(signs,i,m)
      B=set(dm.diagram(kap(signs,m))); Bp=set(dm.diagram(kap(sp,m)))
      if not Bp<=B or len(B-Bp)!=1: continue
      x=list(B-Bp)[0]
      for j in range(1,3 if m==4 else 4):
        Mp=all_maps(sorted(Bp),j); M=all_maps(sorted(B),j)
        fib=Counter()
        for G in M: fib[tuple(sorted((b,v) for b,v in G.items() if b!=x))]+=1
        for Gp in Mp:
          key=tuple(sorted(Gp.items())); w0=weight(Gp,sorted(Bp),j,m); c=cpair(w0,i,m)
          T=fib[key]-1; tot+=1
          cnt[T-c]+=1
          if fib[key]==0: neg+=1
print("U=T-c distribution:",sorted(cnt.items())," empty fibres:",neg," total",tot)
