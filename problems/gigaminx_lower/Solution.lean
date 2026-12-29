/- Your proof goes here.  Longer proofs can use `problems.gigaminx_lower.Solution.Part1` and so on
(files in `Solution/`). -/
import OpenCube

open OpenCube OpenCube.Problems OpenCube.PolyLayers

/-- The number you prove.  Larger is better. -/
def claimedN : ℕ := sorry

/-- Any number of moves that is enough for every position is at least `claimedN`. -/
theorem gigaminx_lower : ∀ d : ℕ, GodLE (Dodeca.colorSolved Set.univ) Dodeca.blocks d → claimedN ≤ d := sorry
