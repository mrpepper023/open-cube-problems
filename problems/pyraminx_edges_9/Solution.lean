import OpenCube
import OpenCube.PyraminxEdges

open OpenCube OpenCube.Problems

theorem pyraminx_edges_le_9 : GodLE (tetra.solved {Kind.edge}) tetra.anyTurn 9 :=
  PyraminxEdges.pyraminx_edges_le_9

-- Self-test: the accepted proof, sent in again.
