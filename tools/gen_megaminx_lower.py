"""Data for OpenCube/MegaminxLower.lean (the Megaminx needs at least 48 turns).

* Forbidden-set automaton: after a move of face f, a later move of g is redundant when g = f, or when
  g commutes with f and either g < f or g was already redundant.  Words that avoid redundant moves
  are the normal forms of the turn sequences, and there are only 46 reachable sets.
* Transversals: 48 base stickers, and for each a list of words that fix the earlier base stickers and
  send this one to every place it can go.  The orbit sizes multiply to the number of positions.
Every word is a conjugate of one pure 3-cycle of corners or edges, so it stays short.
Nothing here is trusted: Lean checks every row.
"""
import sys
from collections import deque
from math import prod
from puzzles import *

P=Poly(DODECA); n=180
gen=[P.array(f,KINDS) for f in range(12)]                       # sticker index 60*kind + 5*face + i
def comp(a,b): return [a[x] for x in b]                         # a after b
MV=[]
for f in range(12):
    p=list(range(n))
    for j in range(1,5): p=comp(gen[f],p); MV.append(p)         # move 4*f + j-1
inv=lambda m: 4*(m//4)+3-m%4
def ev(w):                                                       # w[0] acts first
    p=list(range(n))
    for m in w: p=comp(MV[m],p)
    return p
def winv(w): return [inv(m) for m in reversed(w)]
def red(w):
    r=[]
    for m in w:
        if r and r[-1]//4==m//4:
            j=(r.pop()%4+1+m%4+1)%5
            if j: r.append(4*(m//4)+j-1)
        else: r.append(m)
    return r
piece={}
for a in range(12):
    for i in range(5):
        d=(a,i); c=[d,P.next(P.twin[d])]; c.append(P.next(P.twin[c[1]]))
        ix=[5*x+y for x,y in c]; piece[5*a+i]=min(ix)
        e=[60+5*x+y for x,y in (d,P.twin[d])]; piece[60+5*a+i]=min(e)

def base_cycle(lo,hi):
    """Shortest commutator [x y x', z] or [x y z.., w] that is one 3-cycle of pieces inside lo..hi-1."""
    def good(p):
        mv=[s for s in range(120) if p[s]!=s]
        return mv and all(lo<=s<hi for s in mv) and len({piece[s] for s in mv})==3 and all(p[p[p[s]]]==s and piece[p[s]]!=piece[s] for s in mv)
    near=[m for m in range(48)]
    for x in range(4):
        for y in near:
            for t in ([x,y,inv(x)],[x,y]):
                T=ev(t); Ti=ev(winv(t))
                for z in near:
                    p=comp(MV[inv(z)],comp(Ti,comp(MV[z],T)))
                    if good(p): return red(t+[z]+winv(t)+[inv(z)])
    for x in range(4):                                           # [x y z, w y w'] style, longer
        for y in near:
            for z in near:
                if y//4==x//4 or z//4==y//4: continue
                for t in ([x,y,z],[x,y,z,inv(y),inv(x)],[x,y,z,inv(x)]):
                    T=ev(t); Ti=ev(winv(t))
                    for w in near:
                        p=comp(MV[inv(w)],comp(Ti,comp(MV[w],T)))
                        if good(p): return red(t+[w]+winv(t)+[inv(w)])
    raise SystemExit("no 3-cycle found")

def cycles(lo,hi):
    """triple (a,b,c) of stickers -> word of the 3-cycle a->b->c->a, for every aligned triple."""
    w=base_cycle(lo,hi); p=ev(w); a=next(s for s in range(lo,hi) if p[s]!=s)
    t0=(a,p[a],p[p[a]]); par={t0:None}; q=deque([t0])
    while q:
        t=q.popleft()
        for m in range(48):
            u=tuple(MV[m][x] for x in t)
            if u not in par: par[u]=(t,m); q.append(u)
    def word(t):
        g=[]
        while par[t]: t,m=par[t]; g.append(m)
        g.reverse()                                              # g sends t0 to t; conjugate = g w g'
        return red(winv(g)+w+g)
    print("base",len(w),"triples",len(par),file=sys.stderr)
    return par,word

levels=[]; pre=[]
for lo,hi,k in ((0,60,3),(60,120,2)):
    par,word=cycles(lo,hi)
    pieces=sorted({piece[s] for s in range(lo,hi)}); mem={c:[s for s in range(lo,hi) if piece[s]==c] for c in pieces}
    by={}                                                        # (a,b) -> words, shortest first
    depth={}
    for t in par:
        d=0;u=t
        while par[u] : u=par[u][0]; d+=1
        depth[t]=d
    for i in range(len(pieces)-1):
        rest=pieces[i:]; b=rest[0]; rs=[s for c in rest for s in mem[c]]; out={b:[]}
        for x in rs:
            if x==b: continue
            if piece[x]!=b and len(rest)>2:
                t=min((t for t in ((b,x,y) for c in rest[1:] if c!=piece[x] for y in mem[c]) if t in par),key=depth.get)
                out[x]=word(t)
        if len(rest)>2: twist_third=[s for c in rest[2:] for s in mem[c]]
        else: twist_third=[s for c in pieces[:i] for s in mem[c]]
        for x in mem[b]:
            if x==b: continue
            best=None; o=mem[rest[1]]                            # b->y->z->b, then back by b->z->y2->b
            for y,y2 in ((y,y2) for y in o for y2 in o if y!=y2):
                for z in twist_third:
                    s,t=(b,y,z),(b,y2,z)
                    if s not in par or t not in par or best and depth[s]+depth[t]>=best[0]: continue
                    w=red(word(s)+winv(word(t))); p=ev(w)
                    if p[b]==x and all(p[s]==s for s in pre): best=(depth[(b,y,z)]+depth[t],w)
            assert best,(b,x); out[x]=best[1]
        for x,w in out.items():
            p=ev(w); assert p[b]==x and all(p[s]==s for s in pre)
        levels.append((b,[out[x] for x in sorted(out)])); pre.append(b)
N=F(20)//2*3**19*F(30)//2*2**29
assert prod(len(w) for _,w in levels)==N
print("levels",len(levels),"words",sum(len(w) for _,w in levels),"longest",max(len(x) for _,w in levels for x in w),
      "lookups",sum(len(x)*(i+1) for i,(_,w) in enumerate(levels) for x in w),file=sys.stderr)

# automaton
adj=[[any(P.twin[(a,i)][0]==b for i in range(5)) for b in range(12)] for a in range(12)]
def nxt(S,f): return sum(1<<g for g in range(12) if g==f or (not adj[f][g] and (S>>g&1 or g<f)))
st=[0]
for S in st:
    for f in range(12):
        if not S>>f&1 and nxt(S,f) not in st: st.append(nxt(S,f))
nx=[[st.index(nxt(S,f)) if not S>>f&1 else 0 for f in range(12)] for S in st]
v=[1]*len(st)
for _ in range(47): v=[1+4*sum(v[nx[s][f]] for f in range(12) if not st[s]>>f&1) for s in range(len(st))]
print("states",len(st),"words of length <= 47 / positions = %.4f"%(v[0]/N),file=sys.stderr); assert v[0]<N

def pack(xs,w): return sum(x<<(w*i) for i,x in enumerate(xs))
def tree(xs):
    if len(xs)==1: return f"(.leaf {xs[0]})"
    return f"(.node {tree(xs[0::2])} {tree(xs[1::2])})"
out=["/- Generated by tools/gen_megaminx_lower.py.  Nothing here is trusted: every row is checked. -/",
     "import OpenCube.Certificate","","namespace OpenCube.MegaminxLower",""]
rows=[pack(p,8) for p in MV]+[0]*16
out+=["/-- Sticker images, 180 bytes to a move. -/",f"def mData : Tree := {tree(rows)}",""]
out+=["/-- The forbidden sets, as bit masks. -/",f"def forb : Tree := {tree(st+[0]*(64-len(st)))}",""]
out+=["/-- Next state, 12 six-bit entries to a state. -/",f"def next : Tree := {tree([pack(r,6) for r in nx]+[0]*(64-len(nx)))}",""]
out+=["/-- Base stickers. -/",f"def bases : List ℕ := {[b for b,_ in levels]}",""]
for i,(b,ws) in enumerate(levels):
    out.append(f"def w{i} : List ℕ := {[pack([m+1 for m in w],6) for w in ws]}")
out+=["","end OpenCube.MegaminxLower",""]
open("../OpenCube/MegaminxLowerData.lean","w").write("\n".join(out))
