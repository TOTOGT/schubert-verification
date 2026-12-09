"""Long-root investigation (computational evidence, NOT a proof).
Path model of the manuscript admissible maps (segment v = shape of level ideal L_v, displacement sigma_v/2), Littelmann root operators
implemented from Definitions 2-3 of Littelmann (cambridge.pdf, Sec.1; verbatim reading), compared with the word (KN/Lecouvey) crystal.
Usage: python3 crystal_string_probe.py [path-to-schubert-pkg/evidence]   (reads weighted_char_vs_maps.py, demazure_vs_maps_lib.py, oneBox_failures.txt there)"""
import sys, itertools, os
from collections import defaultdict, Counter
import sys, re
EV=sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','schubert-pkg','evidence')   # directory of the v8 evidence/ folder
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


print('=== T1: path model closure/weights/injectivity ===')
(lambda: None)()
# step 1: path model faithful to weight; closure under f,e within full set
for m in (2,3):
  for j in (1,2,3):
    signs=tuple([-1]*m); boxes=sorted(dm.diagram(kap(signs,m)))
    M=all_maps(boxes,j)
    P=[path_of(G,boxes,j,m) for G in M]
    inj=len(set(P))==len(P)
    wok=all(tuple(j-sum(1 for s in p if s[i]==-1) for i in range(m))==weight(G,boxes,j,m) for G,p in zip(M,P))
    S=set(P); closed=True; chain=True
    for p in P:
      for i in range(m):
        for op in (f_op,e_op):
          q=op(p,i,m)
          if q is not None and q not in S: closed=False
    print(m,j,len(P),"injective",inj,"weights",wok,"closed under e,f",closed)


print('=== T2: Demazure recursion P(S0)=U f^n P(S0-prime) ===')
(lambda: None)()

import itertools
def cpair(w,i,m): return w[i]-w[i+1] if i<m-1 else w[m-1]
tot=ok=0; fails=[]
for m in range(2,5):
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
        U=set()
        for p in Pp:
          q=p
          while q is not None: U.add(q); q=f_op(q,i,m)
        tot+=1
        if U==P: ok+=1
        else: fails.append((m,signs,i,j,len(P),len(U),len(Pp<=P and Pp or [])))
print("recursion P(S0)=U f^n P(S0-prime) :",ok,"/",tot); print(fails[:5])


print('=== T3: string-wise cancellation (string,depth) buckets ===')
(lambda: None)()

import itertools
def cpair(w,i,m): return w[i]-w[i+1] if i<m-1 else w[m-1]
def top_depth(p,i,m):
    d=0
    while True:
        q=e_op(p,i,m)
        if q is None: return p,d
        p=q; d+=1
tot=ok=0; bad=[]; nonstr=0
for m in range(2,5):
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
        net=defaultdict(int)
        for p in P:
            t,d=top_depth(p,i,m); net[(t,d)]+=1
        for p in Pp:
            t,d=top_depth(p,i,m)
            w=tuple(j-sum(1 for s in p if s[x]==-1) for x in range(m))
            c=cpair(w,i,m)
            if c>=0:
                for k in range(c+1): net[(t,d+k)]-=1
            elif c<=-2:
                for k in range(1,-c): net[(t,d-k)]+=1
        tot+=1
        if all(v==0 for v in net.values()): ok+=1
        else: bad.append((m,signs,i,j,[(k,v) for k,v in net.items() if v][:3]))
print("string-wise net zero:",ok,"/",tot); print(bad[:4])


print('=== T4: P-prime meets each string in top-only or whole string ===')
(lambda: None)()

import itertools
def top_depth(p,i,m):
    d=0
    while True:
        q=e_op(p,i,m)
        if q is None: return p,d
        p=q; d+=1
pat=Counter()
for m in range(2,5):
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
        S=defaultdict(lambda:[set(),set()])
        for p in P: t,d=top_depth(p,i,m); S[t][0].add(d)
        for p in Pp: t,d=top_depth(p,i,m); S[t][1].add(d)
        for t,(a,b) in S.items():
            L=max(a)
            full=(a==set(range(L+1)))
            kind='whole' if b==set(range(L+1)) else ('top-only' if b=={0} else 'OTHER')
            pat[(full,kind)]+=1
for k,v in sorted(pat.items()): print("P(S0) string complete=%s, P(S0-prime) meets it in: %s -> %d strings"%(k[0],k[1],v))
print("strings with an OTHER intersection pattern:",sum(v for k,v in pat.items() if k[1]=='OTHER'))


print('=== T5: isomorphism with the word crystal ===')
(lambda: None)()

# KN/word crystal (Lecouvey sec 2.1): letters 1..m (+1..m) and bars as ('b',k)
def sig(w,i,m):
    s=[]
    for pos,x in enumerate(w):
        k,bar=x
        if i<m-1:   # node i (0-index) <-> letters i+1,i+2 (1-index)
            if (not bar and k==i+1) or (bar and k==i+2): s.append((pos,'+'))
            elif (bar and k==i+1) or (not bar and k==i+2): s.append((pos,'-'))
        else:
            if (not bar and k==m): s.append((pos,'+'))
            elif bar and k==m: s.append((pos,'-'))
    # cancel adjacent '+-' (plus left of minus)
    st=[]
    for item in s:
        if item[1]=='-' and st and st[-1][1]=='+': st.pop()
        else: st.append(item)
    return st
def fw(w,i,m):
    st=[x for x in sig(w,i,m) if x[1]=='+']
    if not st: return None
    pos=st[0][0]; k,bar=w[pos]; w=list(w)
    if i<m-1: w[pos]=(i+2,False) if not bar else (i+1,True)
    else: w[pos]=(m,True)
    return tuple(w)
def ew(w,i,m):
    st=[x for x in sig(w,i,m) if x[1]=='-']
    if not st: return None
    pos=st[-1][0]; k,bar=w[pos]; w=list(w)
    if i<m-1: w[pos]=(i+1,False) if not bar else (i+2,True)   # '-': (i+2 unbarred)->(i+1) ; (i+1 barred)->(i+2 barred)
    else: w[pos]=(m,False)
    return tuple(w)
def component(m,j):
    hw=tuple((k,False) for _ in range(j) for k in range(1,m+1))
    seen={hw}; fr=[hw]
    while fr:
        w=fr.pop()
        for i in range(m):
            q=fw(w,i,m)
            if q is not None and q not in seen: seen.add(q); fr.append(q)
    return hw,seen
for m in (2,3):
  for j in (1,2,3):
    hw,Wset=component(m,j)
    # path crystal
    signs=tuple([-1]*m); boxes=sorted(dm.diagram(kap(signs,m)))
    P=set(path_of(G,boxes,j,m) for G in all_maps(boxes,j))
    php=tuple(tuple([1]*m) for _ in range(2*j))
    # isomorphism by BFS along f_i
    phi={hw:php}; fr=[hw]; ok=True
    while fr and ok:
        w=fr.pop()
        for i in range(m):
            a=fw(w,i,m); b=f_op(phi[w],i,m)
            if (a is None)!=(b is None): ok=False;break
            if a is not None:
                if a in phi:
                    if phi[a]!=b: ok=False;break
                else: phi[a]=b; fr.append(a)
    inj=len(set(phi.values()))==len(phi)
    eok=all(((ew(w,i,m) is None) and e_op(phi[w],i,m) is None) or (ew(w,i,m) is not None and e_op(phi[w],i,m)==phi[ew(w,i,m)]) for w in phi for i in range(m))
    print(m,j,"KN-word component size",len(Wset),"paths",len(P),"f-isomorphic",ok,"injective",inj,"onto",set(phi.values())==P,"e agrees",eok)


print('=== T6: crystal pairing on the 44 failing classes ===')
(lambda: None)()

m=3; signs=(-1,-1,-1); i=2
sp=dm.s_i(signs,i,m)
B=sorted(dm.diagram(kap(signs,m))); Bp=sorted(dm.diagram(kap(sp,m))); x=(list(set(B)-set(Bp)))[0]
fails=set()
for line in open(''+EV+'/oneBox_failures.txt'):
    mm=re.match(r"m=3 S0sign=\(-1, -1, -1\) i=2 j=(\d) x=\((\d), (\d)\) weight=\(([-\d, ]+)\)",line)
    fails.add((int(mm.group(1)),tuple(int(t) for t in mm.group(4).split(','))))
print("failing classes",len(fails))
def top_depth(p):
    d=0
    while True:
        q=e_op(p,i,m)
        if q is None: return p,d
        p=q;d+=1
def wt(p,j): return tuple(j-sum(1 for s in p if s[t]==-1) for t in range(m))
tot=0; inbucket_zero=True; same_fibre=Counter(); samples=[]
for j in (2,3):
    M=all_maps(B,j); Mp=all_maps(Bp,j)
    path2map={path_of(G,B,j,m):G for G in M}
    P=set(path2map)
    # buckets
    bucket=defaultdict(lambda:[[],[]])  # (top,depth)->[pos list, neg list]
    for G in M:
        p=path_of(G,B,j,m); t,d=top_depth(p); bucket[(t,d)][0].append(('G',p))
    for Gp in Mp:
        p=path_of(Gp,Bp,j,m); t,d=top_depth(p); w=wt(p,j)
        c=w[i]
        if c>=0:
            q=p
            for k in range(c+1):
                bucket[(t,d+k)][1].append(('neg',p,k,q))
                q=f_op(q,i,m)
        elif c<=-2:
            q=p
            for k in range(1,-c):
                q=e_op(q,i,m); bucket[(t,d-k)][0].append(('ext+',p,k,q))
    for (t,d),(pos,neg) in bucket.items():
        assert len(pos)==len(neg),(j,t,d,len(pos),len(neg))
    # for failing classes: pair negatives with the G = f^k p'
    for (jj,wc) in fails:
        if jj!=j: continue
        for (t,d),(pos,neg) in bucket.items():
            for n in neg:
                _,p,k,q=n
                if wt(q,j)!=wc: continue
                tot+=1
                Gq=path2map[q]; Gp={b:v for b,v in Gq.items() if b!=x}
                inf = tuple(sorted(Gp.items()))==tuple(sorted(  # restriction of f^k p' equals G'?
                        next(g for g in Mp if path_of(g,Bp,j,m)==p).items()))
                same_fibre[inf]+=1
                if not inf and len(samples)<3: samples.append((j,wc,k,p,q))
print("buckets balanced (|pos|=|neg|) for j=2,3: OK")
print("crystal-paired negative terms in the 44 failing classes:",tot,"| partner G in the fibre of the same G' (one-box compatible):",same_fibre)
for s in samples: print(s)


print('=== T7: first-segment behaviour along strings ===')

from collections import Counter
def top(p,i,m):
    d=0
    while True:
        q=e_op(p,i,m)
        if q is None: return p,d
        p=q;d+=1
pat=Counter()
for m in (2,3,4):
  for j in range(1,4 if m<4 else 3):
    signs=tuple([-1]*m); boxes=sorted(dm.diagram(kap(signs,m)))
    P=[path_of(G,boxes,j,m) for G in all_maps(boxes,j)]
    tops=set(top(p,i,m)[0] for p in P for i in [0]) if False else None
    for i in range(m):
        seen=set()
        for p in P:
            t,_=top(p,i,m)
            if t in seen: continue
            seen.add(t)
            s=[t]; q=t
            while True:
                q=f_op(q,i,m)
                if q is None: break
                s.append(q)
            first=[x[0] for x in s]
            ch=[k for k in range(1,len(s)) if first[k]!=first[k-1]]
            L=len(s)-1
            pat[('long' if i==m-1 else 'short', 'changes',tuple(ch)[:3], 'L>=%d'%min(L,3))]+=1
print('first segment sigma_1 along every alpha-string of B(j omega_m): constant, or changes exactly once, at step 1')
for k,v in sorted(pat.items(),key=str): print(k,v)
assert all(k[2] in ((),(1,)) for k in pat)
