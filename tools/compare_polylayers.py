"""stdin = output of DumpPolyLayers.lean.  Every Lean block turn must equal polylayers.py."""
import sys
from polylayers import *
n=0
T=lambda s:str(s[0])+"".join(map(str,s[1])); D=lambda s:f"{s[0]},{s[1][0]},{s[1][1]}"
for line in sys.stdin:
    if line[:2] not in ("T ","D "): continue
    h,im=line.split(":"); k,g,b,j=h.split(); g,b,j=int(g),int(b),int(j)
    if k=="T": want={T(a):T(c) for a,c in tetra_turn(5,g,b,j).items()}
    else: want={D(a):D(c) for a,c in dodeca_turn(5,g,b,j).items()}
    got=dict(x.split(">") for x in im.split()); assert got==want,(k,g,b,j); n+=1
assert n==4*5*2+12*2*4,n
print("all",n,"block turns agree")
