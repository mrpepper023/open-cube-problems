import subprocess,sys
from puzzles import *
def power(a,k):
    r=list(range(len(a)))
    for _ in range(k): r=[a[x] for x in r]
    return r
def run(name,gens):
    inp=f"{len(gens[0])} {len(gens)}\n"+"\n".join(" ".join(map(str,g)) for g in gens)
    print(name); print(" ",subprocess.run([sys.argv[1]],input=inp,text=True,capture_output=True,check=True).stdout,end="",flush=True)
cube,dod,tet=Poly(CUBE),Poly(DODECA),Poly(TETRA)
def G(p,k,fs,ks): return [power(p.array(f,k),e) for f in fs for e in ks]
run("pyraminx core, HTM",G(tet,("edge","center"),range(4),(1,2)))
run("pyraminx edges only, HTM",G(tet,("edge",),range(4),(1,2)))
# 2x2x2 up to rotation = corners under three mutually adjacent faces
run("2x2x2, HTM",G(cube,("corner",),(0,2,4),(1,2,3)))
run("2x2x2, QTM",G(cube,("corner",),(0,2,4),(1,3)))
run("2x2x2, one direction only",G(cube,("corner",),(0,2,4),(1,)))
run("3x3x3 half turns only (square group)",G(cube,("corner","edge"),range(6),(2,)))
run("3x3x3 half turns only, super",G(cube,KINDS,range(6),(2,)))
