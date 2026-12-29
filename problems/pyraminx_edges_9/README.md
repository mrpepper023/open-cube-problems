# The edges of the Pyraminx need at most 9 turns

Look only at the six edges of the Pyraminx. Every arrangement can be solved in at most 9 turns.

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `tetra.solved {Kind.edge}` | every edge sticker is home; nothing else is asked |
| `tetra.anyTurn` | one move = a third of a turn of one face, either way: 8 moves |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- Known by exhaustive search: 11,520 positions, and 9 turns are needed (`tools/small.out`).
- Proved here. The accepted `Solution.lean` is the worked example for proofs by table.

## Dead ends

None reported yet.
