# Solve every Master Kilominx in at most N moves

Find the smallest N for which Lean verifies that every Master Kilominx position can be solved in at most N moves.

This is a **record** problem: replace the `sorry` of `claimedN` by a plain decimal number and prove the theorem for it. Smaller is better.

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `Dodeca.colorSolvedUpToRotation Dodeca.masterKilominx` | every sticker is on a face of its own color, with the puzzle held any way round (no fixed centers) |
| `Dodeca.blocks` | one move = turning the outer layer, or the outer two layers together, of one face by any angle (OBTM): 96 moves |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- No upper bound was found: any N is a first record.

## Dead ends

None reported yet.
