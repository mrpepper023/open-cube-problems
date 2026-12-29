# Prove that every 3×3×3 can be solved in N quarter turns

God's number of the 3×3×3 is 26 in quarter turns. Find the smallest N that you can prove within the compute budget.

This is a **record** problem: replace the `sorry` of `claimedN` by a plain decimal number and prove the theorem for it. Smaller is better.

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `cube.solved plain` | every corner and edge sticker is home; the marks on the centers are ignored |
| `cube.unitTurn` | one move = a 90° turn of one face, either way (QTM) |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- The value is settled by exhaustive computer searches of decades of CPU time. The question here is how close a proof can come within the compute budget.
- No Lean proof was found. A bound N in face turns gives 2N here (`cube_qtm_of_htm` in `OpenCube/Variants.lean`).

## Dead ends

None reported yet.
