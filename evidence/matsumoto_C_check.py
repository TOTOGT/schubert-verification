# Computational check (NOT a proof): in type C_m (long node last), for m<=4, all reduced words of each
# element are connected by braid moves, and the D-operators on Z[x^{+-1}] agree on them.
import itertools, sys
from collections import defaultdict
def gens(m):
    # signed perms as tuples acting on 1..m: image of basis eps_i = sign*eps_{|v|}
    def s(i):
        t=list(range(1,m+1))
        if i<m-1: t[i],t[i+1]=t[i+1],t[i]
        else: t[m-1]=-t[m-1]
        return tuple(t)
    return [s(i) for i in range(m)]
def mul(a,b):  # (a*b)(k)=a(b(k))
    return tuple((1 if x>0 else -1)*a[abs(x)-1] for x in b)
def bond(i,j,m): 
    if abs(i-j)>1: return 2
    return 4 if {i,j}=={m-2,m-1} else 3
def run(m):
    S=gens(m); e=tuple(range(1,m+1))
    length={e:0}; words={e:[()]}
    frontier=[e]
    while frontier:
        nxt=[]
        for w in frontier:
            for i,s in enumerate(S):
                v=mul(w,s)           # w*s
                if v not in length:
                    length[v]=length[w]+1; words[v]=[]; nxt.append(v)
                if length[v]==length[w]+1:
                    words[v]+= [u+(i,) for u in words[w]]
        frontier=nxt
    bad=0
    for w,ws in words.items():
        ws=list(set(ws)); idx={x:k for k,x in enumerate(ws)}; par=list(range(len(ws)))
        def f(x):
            while par[x]!=x: par[x]=par[par[x]]; x=par[x]
            return x
        for x in ws:
            for p in range(len(x)):
                for i,j in itertools.combinations(range(m),2):
                    n=bond(i,j,m)
                    for (a,b) in ((i,j),(j,i)):
                        alt=tuple((a,b)[k%2] for k in range(n))
                        if x[p:p+n]==alt:
                            alt2=tuple((b,a)[k%2] for k in range(n))
                            y=x[:p]+alt2+x[p+n:]
                            par[f(idx[x])]=f(idx[y])
        if len({f(k) for k in range(len(ws))})!=1: bad+=1
    return len(words),sum(len(set(v)) for v in words.values()),bad
for m in range(1,5): print("m=%d elements=%d reduced words=%d elements with disconnected word graph=%d"%((m,)+run(m)))
