/- Your proof goes here.  Longer proofs can use `problems.professor_pyraminx_lower.Solution.Part1` and so on
(files in `Solution/`). -/
import OpenCube

open OpenCube OpenCube.Problems OpenCube.PolyLayers

/-- The number you prove.  Larger is better. -/
def claimedN : ℕ := sorry

/-- Any number of moves that is enough for every position is at least `claimedN`. -/
theorem professor_pyraminx_lower : ∀ d : ℕ, GodLE (Tetra.colorSolved 5) (Tetra.blocks 5) d → claimedN ≤ d := sorry
