# Solve every Kilominx in at most N turns

The Kilominx is the Megaminx with corners only. Find the smallest N for which Lean verifies that every position can be solved in at most N turns.

This is a **record** problem: replace the `sorry` of `claimedN` by a plain decimal number and prove the theorem for it. Smaller is better.

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `dodeca.solvedUpToRotation {Kind.corner}` | every corner is right, with the puzzle held any way round (the Kilominx has no fixed centers) |
| `dodeca.anyTurn` | one move = any turn of one of the 12 faces (72°, 144°, either way): 48 moves |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- 31 is reported, not verified in Lean ([source](https://www.speedsolving.com/wiki/index.php/God's_Algorithm), [discussion](https://www.speedsolving.com/threads/kilominx-gods-number-bounds.67278/)).
- No better value was found in the literature search; that is not proof that none exists.

## Dead ends

None reported yet.
