# God's number of the Pyraminx is 11

Without its tips, every position of the Pyraminx can be solved in 11 turns, and some position needs 11.

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `tetra.solved {Kind.edge, Kind.center}` | every edge is home and every axial piece has the right orientation; the tips, which turn on their own, are left out |
| `tetra.anyTurn` | one move = a third of a turn of one face, either way: 8 moves |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- Known by exhaustive search: 933,120 positions (`tools/small.out`, [source](https://en.wikipedia.org/wiki/Pyraminx)). No proof in a proof assistant was found.

## Dead ends

- The table of `pyraminx-edges-9` scaled up directly: there are 81 times as many positions, which would take hours. Use symmetry or split the coordinates first.
