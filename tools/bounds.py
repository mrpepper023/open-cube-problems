"""Counting lower bounds for every (puzzle, state model, metric).
Moves on disjoint commuting blocks: 1/W = sum over cliques of prod(1/A_v - 1), A_v = length series of block v.
Cube: 3 axis blocks, no two commute.  Megaminx: 12 face blocks, non-adjacent faces commute
(independent sets of the icosahedron graph: 1, 12, 36, 20)."""
from fractions import Fraction
from puzzles import F
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def pw(p,k):
    r=[1]
    for _ in range(k): r=mul(r,p)
    return r
def add(a,b):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def bound(A,cl,N):
    K=len(cl)-1; y=add([1],[-x for x in A]); den=[0]
    for k,c in enumerate(cl): den=add(den,[c*x for x in mul(pw(y,k),pw(A,K-k))])
    num=pw(A,K); s=[]; tot=0; d=0
    while True:
        v=(num[d] if d<len(num) else 0)-sum(den[i]*s[d-i] for i in range(1,min(len(den),d+1)))
        s.append(v); tot+=v
        if tot>=N: return d
        d+=1
c3=F(8)*3**7*F(12)*2**11//2; mega=F(20)//2*3**19*F(30)//2*2**29
q=[1,2,1]
# axis group Z4xZ4: number of elements by length in each metric
# slice: one layer-turn of outer or middle layer; axial: any simultaneous turn on one axis
cube={"QTM":mul(q,q),"HTM":pw([1,3],2),"STM":[1,9,6],"ATM":[1,15]}
assert all(sum(v)==16 for v in cube.values())
mm={"any angle (HTM)":[1,4],"72 degrees only":[1,2,2]}
for name,N in (("3x3x3",c3),("3x3x3 super",c3*2048)):
    print(name,{m:bound(A,[1,3],N) for m,A in cube.items()})
for name,N in (("megaminx",mega),("megaminx super",mega*5**12)):
    print(name,{m:bound(A,[1,12,36,20],N) for m,A in mm.items()})
print("kilominx (up to rotation)",{m:bound(A,[1,12,36,20],F(20)//2*3**19//60) for m,A in mm.items()})
