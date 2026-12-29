/- Your proof goes here.  Longer proofs can use `problems.pyraminx_11.Solution.Part1` and so on
(files in `Solution/`). -/
import OpenCube

open OpenCube OpenCube.Problems

/-- Every position can be solved in at most 11 turns. -/
theorem pyraminx_le_11 : GodLE (tetra.solved {Kind.edge, Kind.center}) tetra.anyTurn 11 := sorry

/-- Some position cannot be solved in 10 turns. -/
theorem pyraminx_ge_11 : ¬ GodLE (tetra.solved {Kind.edge, Kind.center}) tetra.anyTurn 10 := sorry
