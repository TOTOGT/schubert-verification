"""Level-word structure of the cover step (investigation record, NOT a proof).
For a cover S0' -> S0 at node i adding box x, and an admissible map G' on S0', each level v=1..2j has the
shifted diagram L_v = {G' <= 2j - v}.  With a = m-i-1 (the part that grows; a=0 for the long node, 'always present'),
level types: A = (a in parts, a+1 not), B = (a not, a+1 in), C = both, N = neither.
Checked: (1) T = (number of initial A-levels that admit x) -- the fibre length is a run of A's at the start;
         (2) c_i(wt0) = (#A - #B) (i<m-1) resp. (#A-#B)/2 (long node)."""
import os, itertools
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'cover_fibre_probe.py')).read().split("stats=defaultdict(int)")[0])
from collections import Counter
ok1=ok2=tot=eq=0; bad=[]
for m in range(1,5):
  for signs in itertools.product([1,-1],repeat=m):
    if all(x==1 for x in signs): continue
    for i in range(m):
      if dm.simple_pair(signs,i,m)>=0: continue
      sp=dm.s_i(signs,i,m); B=set(dm.diagram(kap(signs,m))); Bp=set(dm.diagram(kap(sp,m)))
      if not Bp<=B or len(B-Bp)!=1: continue
      x=list(B-Bp)[0]; a=m-i-1
      for j in range(1,3 if m==4 else 4):
        M=all_maps(sorted(B),j); Mp=all_maps(sorted(Bp),j)
        fib=Counter()
        for G in M: fib[tuple(sorted((b,v) for b,v in G.items() if b!=x))]+=1
        for Gp in Mp:
          word=[]
          for v in range(1,2*j+1):
            L=[y for y in Bp if Gp[y]<=2*j-v]; P=parts_of(L)
            if a==0: word.append('B' if 1 in P else 'A'); continue
            ina = a in P; inb=(a+1) in P
            word.append('A' if ina and not inb else 'B' if (not ina) and inb else 'C' if ina and inb else 'N')
          key=tuple(sorted(Gp.items())); T=fib[key]-1
          w0=weight(Gp,sorted(Bp),j,m); c=cpair(w0,i,m)
          nA=word.count('A'); nB=word.count('B')
          cc=(nA-nB) if i<m-1 else (nA-nB)//2
          run=0
          for ch in word:
            if ch=='A': run+=1
            else: break
          tot+=1
          ok2+= (cc==c)
          step=1 if i<m-1 else 2
          ok1+= (T<= run//step); eq+= (T==run//step)
          if cc!=c and len(bad)<3: bad.append((m,signs,i,j,''.join(word),c,cc))
print("T == initial A-run/step:",eq); print("cases",tot,"c==(#A-#B)(/2):",ok2,"  T <= initial A-run/step:",ok1)
print(bad)
