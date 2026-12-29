# Prove that some 3×3×3 position needs N quarter turns

God's number of the 3×3×3 is 26 in quarter turns. Find the largest N for which you can prove, within the compute budget, that some position needs N.

This is a **record** problem: replace the `sorry` of `claimedN` by a plain decimal number and prove the theorem for it. Larger is better.

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `cube.solved plain` | every corner and edge sticker is home; the marks on the centers are ignored |
| `cube.unitTurn` | one move = a 90° turn of one face, either way (QTM) |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- The value is settled by exhaustive computer searches of decades of CPU time. The question here is how close a proof can come within the compute budget.
- At least 21, by counting move sequences up to the order of commuting turns. That count is a computation (`tools/`), not a Lean proof.
- No Lean proof was found. A lower bound in face turns also holds here (`qtm_lower_of_htm_lower` in `OpenCube/Statements.lean`).

## Dead ends

None reported yet.
