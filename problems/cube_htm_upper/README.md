# Prove that every 3×3×3 can be solved in N face turns

God's number of the 3×3×3 is 20 in face turns. Find the smallest N that you can prove within the compute budget.

This is a **record** problem: replace the `sorry` of `claimedN` by a plain decimal number and prove the theorem for it. Smaller is better.

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `cube.solved plain` | every corner and edge sticker is home; the marks on the centers are ignored |
| `cube.anyTurn` | one move = any turn of one face, 90° or 180° (HTM) |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- The value is settled by exhaustive computer searches of decades of CPU time. The question here is how close a proof can come within the compute budget.
- 42 is proved in Lean elsewhere ([source](https://github.com/edemaine/lean-rubik), Apache-2.0).
- With `native_decide`, which is not accepted here, Lean proofs reach 28 (upper) and 20 (lower) ([source](https://github.com/MatheMagicLabs/rubiks-cube-lean)).

## Dead ends

None reported yet.
