/- Your proof goes here.  Longer proofs can use `problems.cube_hamilton_laceable.Solution.Part1` and so on
(files in `Solution/`). -/
import OpenCube

open OpenCube OpenCube.Problems

/-- Any two positions an odd number of quarter turns apart are joined by a walk through every
position. -/
theorem cube_hamilton_laceable (a b : State 6 4) (ha : a ∈ Subgroup.closure cube.unitTurn)
    (w : List (State 6 4)) (hw : ∀ m ∈ w, m ∈ cube.unitTurn) (hodd : Odd w.length)
    (hb : b = w.prod * a) : HamiltonPath plain cube.unitTurn a b := sorry
