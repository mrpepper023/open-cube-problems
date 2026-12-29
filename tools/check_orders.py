"""Fidelity test: the group orders must equal the published state counts."""
from sympy.combinatorics import Permutation, PermutationGroup
from puzzles import *
A=F
cube,dod,tet=Poly(CUBE),Poly(DODECA),Poly(TETRA)
c3=A(8)*3**7*A(12)*2**11//2; mega=A(20)//2*3**19*A(30)//2*2**29
cases=[("3x3x3",cube,("corner","edge"),c3),("3x3x3 super",cube,KINDS,c3*4**6//2),
 ("3x3x3 corners",cube,("corner",),A(8)*3**7),("3x3x3 edges",cube,("edge",),A(12)*2**11),
 ("pyraminx core",tet,("edge","center"),933120),("pyraminx edges",tet,("edge",),11520),
 ("kilominx (fixed frame)",dod,("corner",),A(20)//2*3**19),
 ("megaminx",dod,("corner","edge"),mega),("megaminx super",dod,KINDS,mega*5**12)]
ok=True
for n,p,k,want in cases:
    got=PermutationGroup([Permutation(p.array(f,k)) for f in range(p.F)]).order()
    ok&=got==want; print(f"{n:24s} {got:.6e} {'OK' if got==want else 'MISMATCH want %e'%want}")
raise SystemExit(not ok)
