import OpenCube
import OpenCube.MegaminxLower

open OpenCube OpenCube.Problems

theorem megaminx_ge_48 : ¬ GodLE (dodeca.solved plain) dodeca.anyTurn 47 :=
  MegaminxLower.megaminx_ge_48
