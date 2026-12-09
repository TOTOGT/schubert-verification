"""Unmatched-term analysis of the Demazure defect (investigation record, NOT a proof): after matching fibre index k with string position k, the leftover positive/negative terms are listed per weight; a matching under the relation "G and G differ in at most one box" exists in 236 of 280 weight classes (m<=3). Failures need several boxes raised, as for a Littelmann root operator reflecting a segment."""
import os
HERE=os.path.dirname(os.path.abspath(__file__))   # portable: directory of this script
__file__=os.path.join(HERE,'cover_fibre_probe.py')
exec(open(os.path.join(HERE,'cover_fibre_probe.py')).read().split("stats=defaultdict(int)")[0])
from collections import defaultdict
def study(m,signs,i,j):
  sp=dm.s_i(signs,i,m); B=set(dm.diagram(kap(signs,m))); Bp=set(dm.diagram(kap(sp,m)))
  x=list(B-Bp)[0]; al=alpha(i,m)
  M=all_maps(sorted(B),j); Mp=all_maps(sorted(Bp),j)
  fib=defaultdict(list)
  for G in M: fib[tuple(sorted((b,v) for b,v in G.items() if b!=x))].append(G)
  Up=defaultdict(list); Un=defaultdict(list)
  for Gp in Mp:
    key=tuple(sorted(Gp.items())); w0=weight(Gp,sorted(Bp),j,m); c=cpair(w0,i,m)
    F=sorted(fib[key],key=lambda G:-G[x]); T=len(F)-1   # k-th element: larger value first? index by decreasing level count
    # fibre element with t levels containing x has weight w0 - t*alpha (t steps); sort by weight
    Fw=sorted(F,key=lambda G: weight(G,sorted(B),j,m)[i])
    ws=[weight(G,sorted(B),j,m) for G in F]
    # positive terms: fibre elements ; negative terms: string positions (c>=0): k=0..c
    # matched: k=0..min(T,c) with c>=0 ; unmatched positives: rest
    kk=lambda w: sum(1 for _ in [0])
    # identify fibre element's index k via weight: w0-k*al
    idx={}
    for G,w in zip(F,ws):
      k=[k for k in range(0,T+1) if tuple(w0[t]-k*al[t] for t in range(len(w0)))==w]
      idx[id(G)]=k[0]
    for G,w in zip(F,ws):
      k=idx[id(G)]
      if not (c>=0 and k<=c): Up[w].append(('G',key,k))
    if c>=0:
      for k in range(T+1,c+1): Un[tuple(w0[t]-k*al[t] for t in range(len(w0)))].append(('str',key,k))
    elif c<=-2:
      for k in range(0,-c-1): Up[tuple(w0[t]+(k+1)*al[t] for t in range(len(w0)))].append(('str+',key,k))
  return Up,Un,Bp,B,x
Up,Un,Bp,B,x=study(2,(-1,-1),1,2)
print("box",x)
for w in sorted(set(Up)|set(Un)):
  print(w,"U+:",[(a,[v for _,v in b],k) for a,b,k in Up[w]],"U-:",[(a,[v for _,v in b],k) for a,b,k in Un[w]])

# ---- test: perfect matching under 'differ in at most one box'
def differ(a,b):
  da=dict(a); db=dict(b); return sum(1 for k in da if da[k]!=db[k])
def matching(Up_l,Un_l):
  if len(Up_l)!=len(Un_l): return None
  adj=[[q for q,(_,b,_) in enumerate(Un_l) if differ(p[1],b)<=1] for p in Up_l]
  match={}
  def aug(u,seen):
    for v in adj[u]:
      if v in seen: continue
      seen.add(v)
      if v not in match or aug(match[v],seen): match[v]=u; return True
    return False
  return all(aug(u,set()) for u in range(len(Up_l)))
import itertools
tot=ok=0; fails=[]
for m in range(1,4):
  for signs in itertools.product([1,-1],repeat=m):
    if all(x==1 for x in signs): continue
    for i in range(m):
      if dm.simple_pair(signs,i,m)>=0: continue
      sp=dm.s_i(signs,i,m); B=set(dm.diagram(kap(signs,m))); Bp=set(dm.diagram(kap(sp,m)))
      if not Bp<=B or len(B-Bp)!=1: continue
      for j in (1,2,3):
        Up,Un,_,_,x=study(m,signs,i,j)
        for w in set(Up)|set(Un):
          tot+=1
          r=matching(Up[w],Un[w])
          if r: ok+=1
          elif len(fails)<5: fails.append((m,signs,i,j,w,[(a,[v for _,v in b],k) for a,b,k in Up[w]],[(a,[v for _,v in b],k) for a,b,k in Un[w]]))
print("weights tested",tot,"perfect matching with one-box-difference relation:",ok)
for f in fails: print(f)

# ---- the failing weight classes: minimal total box-difference matchings
import itertools as _it
def hamming(a,b):
  da=dict(a); db=dict(b); return [k for k in da if da[k]!=db[k]]
out=[]; nfail=0; hist={}
for m in range(1,4):
  for signs in _it.product([1,-1],repeat=m):
    if all(x==1 for x in signs): continue
    for i in range(m):
      if dm.simple_pair(signs,i,m)>=0: continue
      sp=dm.s_i(signs,i,m); B=set(dm.diagram(kap(signs,m))); Bp=set(dm.diagram(kap(sp,m)))
      if not Bp<=B or len(B-Bp)!=1: continue
      for j in (1,2,3):
        Up,Un,_,_,x=study(m,signs,i,j)
        for w in sorted(set(Up)|set(Un)):
          if matching(Up[w],Un[w]): continue
          nfail+=1
          P=Up[w]; N=Un[w]
          best=None
          for perm in _it.permutations(range(len(N))):
            cost=sum(len(hamming(P[a][1],N[perm[a]][1])) for a in range(len(P)))
            if best is None or cost<best[0]: best=(cost,perm)
          cost,perm=best
          for a in range(len(P)):
            d=hamming(P[a][1],N[perm[a]][1]); hist[len(d)]=hist.get(len(d),0)+1
            gp=dict(P[a][1]); gn=dict(N[perm[a]][1])
            out.append("m=%d S0sign=%s i=%d j=%d x=%s weight=%s | +%s k=%d  <->  -%s k=%d | boxes changed: %s"%(m,signs,i,j,x,w,P[a][0],P[a][2],N[perm[a]][0],N[perm[a]][2],[(b,gp[b],gn[b]) for b in d]))
print("failing weight classes:",nfail," box-difference histogram of the optimal pairing:",hist)
open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'oneBox_failures.txt'),'w').write("\n".join(out)+"\n")
