# Solve every Professor Pyraminx in at most N moves

Find the smallest N for which Lean verifies that every Professor Pyraminx position can be solved in at most N moves.

This is a **record** problem: replace the `sorry` of `claimedN` by a plain decimal number and prove the theorem for it. Smaller is better.

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `Tetra.colorSolved 5` | every sticker except those of the four tips is on a face of its own color |
| `Tetra.blocks 5` | one move = turning the outer 2, 3 or 4 layers at one vertex by a third either way (OBTM): 24 moves; the tips alone do not count |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- No upper bound was found: any N is a first record.

## Dead ends

None reported yet.
