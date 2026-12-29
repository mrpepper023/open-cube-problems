/- Prints every face turn as "solid face step : images", for tools/compare_lean.py. -/
import OpenCube.Variants
open OpenCube
def kinds : List Kind := [.corner, .edge, .center]
def kn : Kind → Nat | .corner => 0 | .edge => 1 | .center => 2
def dump {F k : ℕ} [NeZero k] (name : String) (P : Solid F k) : IO Unit := do
  for f in List.finRange F do
    for j in List.finRange k do
      let im := kinds.flatMap fun c => (List.finRange F).flatMap fun a => (List.finRange k).map fun i =>
        let r := turnFun P.twin f j (c, (a, i)); (kn r.1 * F + r.2.1.val) * k + r.2.2.val
      IO.println s!"{name} {f} {j} : {" ".intercalate (im.map toString)}"
#eval dump "cube" cube
#eval dump "tetra" tetra
#eval dump "dodeca" dodeca
