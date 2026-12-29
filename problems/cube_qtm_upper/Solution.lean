/- Your proof goes here.  Longer proofs can use `problems.cube_qtm_upper.Solution.Part1` and so on
(files in `Solution/`). -/
import OpenCube

open OpenCube OpenCube.Problems

/-- The number you prove.  Smaller is better. -/
def claimedN : ℕ := sorry

/-- Every position can be solved in at most `claimedN` moves; the cap rules out trivial bounds. -/
theorem qtm_upper : claimedN ≤ 10000 ∧
    GodLE (cube.solved plain) cube.unitTurn claimedN := sorry
