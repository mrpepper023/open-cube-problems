/- Your proof goes here.  Longer proofs can use `problems.cube_stm_le_19.Solution.Part1` and so on
(files in `Solution/`). -/
import OpenCube

open OpenCube OpenCube.Problems

/-- Every position can be solved in at most 19 moves. -/
theorem stm_le_19 : GodLE (cube.solved plain) sliceTurn 19 := sorry
