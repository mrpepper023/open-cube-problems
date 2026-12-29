"""Face-turning puzzles from a polyhedron's directed edges ("darts").

A dart (f, i) is the i-th boundary edge of face f, counter-clockwise seen from outside, starting at
vertex v_i.  Each sticker kind is indexed by darts:
  corner (f,i): the sticker on face f of the corner piece at v_i
  edge   (f,i): the sticker on face f of the edge piece on that edge
  center (f,i): the mark on the center of f that points at v_i  (the orientation variant)
Turning face f by one step moves, for every i:
  center (f,i) -> (f,i+1);  edge (f,i) -> (f,i+1), twin(f,i) -> twin(f,i+1)
  corner (f,i) -> (f,i+1), twin(f,i-1) -> twin(f,i), next(twin(f,i)) -> next(twin(f,i+1))
"""
from math import factorial as F

CUBE = [[0,1,2,3],[4,7,6,5],[0,4,5,1],[2,6,7,3],[1,5,6,2],[0,3,7,4]]   # faces 2k, 2k+1 are opposite
TETRA = [[0,1,2],[0,3,1],[1,3,2],[2,3,0]]
def dodeca():
    # top 0-4, upper belt 5-9 (below top vertex i), lower belt 10-14, bottom 15-19
    t=[0,1,2,3,4]
    f=[t]
    for i in range(5):
        j=(i+1)%5; f.append([j,i,5+i,10+i,5+j])
    for i in range(5):
        j=(i+1)%5; f.append([5+j,10+i,15+i,15+j,10+j])
    f.append([19,18,17,16,15])
    return f
DODECA = dodeca()
KINDS = ("corner","edge","center")

class Poly:
    def __init__(s, faces):
        s.faces=faces; s.F=len(faces); s.k=len(faces[0])
        at={(f[i],f[(i+1)%s.k]):(a,i) for a,f in enumerate(faces) for i in range(s.k)}
        assert len(at)==s.F*s.k
        s.twin={(a,i):at[(f[(i+1)%s.k],f[i])] for a,f in enumerate(faces) for i in range(s.k)}
    def next(s,d,n=1): return (d[0],(d[1]+n)%s.k)
    def turn(s,f):
        """dict of moved stickers: (kind,dart)->(kind,dart)"""
        m={}
        for i in range(s.k):
            a,b=(f,i),(f,(i+1)%s.k); p=(f,(i-1)%s.k); T=s.twin
            for q in (("center",a,b),("edge",a,b),("edge",T[a],T[b]),("corner",a,b),
                      ("corner",T[p],T[a]),("corner",s.next(T[a]),s.next(T[b]))):
                assert (q[0],q[1]) not in m; m[(q[0],q[1])]=(q[0],q[2])
        assert set(m)==set(m.values()); return m
    def array(s,f,kinds):
        pts=[(K,(a,i)) for K in kinds for a in range(s.F) for i in range(s.k)]
        ix={p:n for n,p in enumerate(pts)}; m=s.turn(f)
        return [ix[m.get(p,p)] for p in pts]
