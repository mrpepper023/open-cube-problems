"""Layered tetrahedra and dodecahedra, the model behind OpenCube/PolyLayers.lean.

Tetrahedron with n layers: a sticker is (v, x), on the face opposite vertex v; x[g] says how far it is
from the face opposite g (0 = on it, n-1 = the tip g).  On each face the three free coordinates add up
to n-1 (triangles pointing up) or n-2 (pointing down).  Turning about vertex g permutes the other three
vertices; the layer of a sticker seen from g is n-1-x[g].

Dodecahedron with 4 layers (Master Kilominx) or 5 (Gigaminx): a sticker is a kind and a dart d, on face
d[0].  layers() lists the faces whose two outer layers contain it.
"""
from itertools import product
from puzzles import *

SPIN=[[0,2,3,1],[3,1,0,2],[1,3,2,0],[2,0,1,3]]               # about each vertex, all the same way round
def tetra_stickers(n): return [(v,x) for v in range(4) for x in product(range(n),repeat=4) if x[v]==0 and sum(x) in (n-1,n-2)]
def tetra_turn(n,g,hi,j):
    """turn the layers 0..hi seen from vertex g"""
    m={}
    for s in tetra_stickers(n):
        v,x=s
        if n-1-x[g]<=hi:
            for _ in range(j):
                y=[0]*4
                for i in range(4): y[SPIN[g][i]]=x[i]
                v,x=SPIN[g][v],tuple(y)
        m[s]=(v,x)
    return m
def is_tip(n,s): return n-1 in s[1]

DOD=Poly(DODECA)
DK={4:("corner","wingA","wingB","xcenter"),5:("corner","wingA","wingB","xcenter","edge","tcenter")}
def layers(kind,d):
    """face -> layer (0 outermost, 1 next); faces not listed are deeper"""
    f=d[0]; a=DOD.twin[d][0]; b=DOD.twin[DOD.next(d,-1)][0]; c=DOD.twin[DOD.next(d)][0]
    return {"corner":{f:0,a:0,b:0},"wingA":{f:0,a:0,b:1},"wingB":{f:0,a:0,c:1},"edge":{f:0,a:0},
            "xcenter":{f:0,a:1,b:1},"tcenter":{f:0,a:1}}[kind]
def spin(g):
    """the dodecahedron turned one step about face g, on darts"""
    m={(g,0):(g,1)}; st=[(g,0)]
    while st:
        d=st.pop()
        for x,y in ((DOD.next(d),DOD.next(m[d])),(DOD.twin[d],DOD.twin[m[d]])):
            if x not in m: m[x]=y; st.append(x)
            else: assert m[x]==y
    return m
SPINS=[spin(g) for g in range(12)]
def dodeca_stickers(n): return [(k,(a,i)) for k in DK[n] for a in range(12) for i in range(5)]
def dodeca_turn(n,g,hi,j):
    m={}
    for k,d in dodeca_stickers(n):
        e=d
        if layers(k,d).get(g,9)<=hi:
            for _ in range(j): e=SPINS[g][e]
        m[(k,d)]=(k,e)
    return m
def arr(m,pts):
    ix={p:i for i,p in enumerate(pts)}; return [ix[m[p]] for p in pts]
