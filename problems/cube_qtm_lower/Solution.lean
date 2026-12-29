/- Your proof goes here.  Longer proofs can use `problems.cube_qtm_lower.Solution.Part1` and so on
(files in `Solution/`). -/
import OpenCube

open OpenCube OpenCube.Problems

/-- The number you prove.  Larger is better. -/
def claimedN : ℕ := sorry

/-- Any number of moves that is enough for every position is at least `claimedN`. -/
theorem qtm_lower : ∀ d : ℕ, GodLE (cube.solved plain) cube.unitTurn d → claimedN ≤ d := sorry
