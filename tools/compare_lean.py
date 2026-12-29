"""stdin = output of Dump.lean.  Every Lean turn must equal the Python model's turn."""
import sys
from puzzles import *
P={"cube":Poly(CUBE),"tetra":Poly(TETRA),"dodeca":Poly(DODECA)}; n=0
for line in sys.stdin:
    if ":" not in line or line.split()[0] not in P: continue
    h,im=line.split(":"); name,f,j=h.split(); p=P[name]; a=p.array(int(f),KINDS)
    r=list(range(len(a)))
    for _ in range(int(j)): r=[a[x] for x in r]
    assert r==list(map(int,im.split())),(name,f,j); n+=1
assert n==6*4+4*3+12*5,n
print("all",n,"turns agree")
# orientation-preserving symmetries = IsRotation
for name,p in P.items():
    c=0
    for t in [(a,i) for a in range(p.F) for i in range(p.k)]:
        m={(0,0):t}; st=[(0,0)]; ok=True
        while st and ok:
            d=st.pop()
            for x,y in ((p.next(d),p.next(m[d])),(p.twin[d],p.twin[m[d]])):
                if x not in m: m[x]=y; st.append(x)
                elif m[x]!=y: ok=False
        c+=ok
    print(name,"rotations",c)
