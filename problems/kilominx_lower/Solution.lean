/- Your proof goes here.  Longer proofs can use `problems.kilominx_lower.Solution.Part1` and so on
(files in `Solution/`). -/
import OpenCube

open OpenCube OpenCube.Problems

/-- The number you prove.  Larger is better. -/
def claimedN : ℕ := sorry

/-- Any number of moves that is enough for every position is at least `claimedN`. -/
theorem kilominx_lower : ∀ d : ℕ, GodLE (dodeca.solvedUpToRotation {Kind.corner}) dodeca.anyTurn d → claimedN ≤ d := sorry
