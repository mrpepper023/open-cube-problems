# Solve every Megaminx in at most N turns

Find the smallest N for which Lean verifies that every Megaminx position can be solved in at most N face turns.

This is a **record** problem: replace the `sorry` of `claimedN` by a plain decimal number and prove the theorem for it. Smaller is better.

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `dodeca.solved plain` | every corner and edge sticker is home; the marks on the centers are ignored |
| `dodeca.anyTurn` | one move = any turn of one of the 12 faces (72°, 144°, either way): 48 moves |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- 133 by a computer search, not a checkable proof; the same project conjectures 114 ([source](https://www.hkhlr.de/en/projects/4006)).
- At least 48 (`megaminx-ge-48`).
- No bound verified in Lean was found: any N is a first record.

## Dead ends

None reported yet.
