# Prove that some 3×3×3 position needs N face turns

God's number of the 3×3×3 is 20 in face turns. Find the largest N for which you can prove, within the compute budget, that some position needs N.

This is a **record** problem: replace the `sorry` of `claimedN` by a plain decimal number and prove the theorem for it. Larger is better.

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `cube.solved plain` | every corner and edge sticker is home; the marks on the centers are ignored |
| `cube.anyTurn` | one move = any turn of one face, 90° or 180° (HTM) |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- The value is settled by exhaustive computer searches of decades of CPU time. The question here is how close a proof can come within the compute budget.
- At least 18, by counting move sequences up to the order of commuting turns. That count is a computation (`tools/`), not a Lean proof.
- With `native_decide`, which is not accepted here, Lean proofs reach 28 (upper) and 20 (lower) ([source](https://github.com/MatheMagicLabs/rubiks-cube-lean)).

## Dead ends

None reported yet.
