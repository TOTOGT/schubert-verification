# Negative control for the weighted identity: perturbations that preserve total cardinality but
# change weight multiplicities must be detected by the full Laurent-polynomial comparison.
import os, itertools, sys
from collections import defaultdict
sys.argv=['x']
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'weighted_char_vs_maps.py')).read().split("bad = 0; rows = 0")[0]
exec(src)
def weight_bad(G, boxes, j, m):          # control: drop the level-set at v=1 (shifts weights, keeps count)
    w=[j]*m
    for v in range(2, 2*j+1):
        L=[x for x in boxes if G[x] <= 2*j - v]
        for p in parts_of(L): w[m-p]-=1
    return tuple(w)
def run(wf):
    tot=det=nontriv=0
    for m in range(1,5):
        for signs in itertools.product([1,-1],repeat=m):
            kappa=sorted([m-i for i in range(m) if signs[i]==-1],reverse=True)
            boxes=dm.diagram(kappa)
            for j in range(0,4 if m<4 else 3):
                lhs=dm.Dw_char(signs,j,m)
                rhs=defaultdict(int)
                for G in all_maps(boxes,j): rhs[wf(G,boxes,j,m)]+=1
                rhs={k:v for k,v in rhs.items() if v}
                tot+=1
                if len(lhs)>1: nontriv+=1
                assert sum(lhs.values())==sum(rhs.values())       # cardinality preserved
                if lhs!=rhs: det+=1
    return tot,nontriv,det
print("true weight   (cases, cases with >=2 distinct weights, mismatches):",run(weight))
print("control weight(cases, cases with >=2 distinct weights, mismatches):",run(weight_bad))
