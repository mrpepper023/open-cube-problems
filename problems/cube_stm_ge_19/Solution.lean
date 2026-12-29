/- Your proof goes here.  Longer proofs can use `problems.cube_stm_ge_19.Solution.Part1` and so on
(files in `Solution/`). -/
import OpenCube

open OpenCube OpenCube.Problems

/-- Some position cannot be solved in 18 moves. -/
theorem stm_ge_19 : ¬ GodLE (cube.solved plain) sliceTurn 18 := sorry
