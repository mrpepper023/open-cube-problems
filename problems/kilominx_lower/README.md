# Some Kilominx position needs at least N turns

Find the largest N for which Lean verifies that some Kilominx position needs at least N turns.

This is a **record** problem: replace the `sorry` of `claimedN` by a plain decimal number and prove the theorem for it. Larger is better.

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `dodeca.solvedUpToRotation {Kind.corner}` | every corner is right, with the puzzle held any way round (the Kilominx has no fixed centers) |
| `dodeca.anyTurn` | one move = any turn of one of the 12 faces (72°, 144°, either way): 48 moves |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- At least 18, by counting move sequences up to the order of commuting turns. That count is a computation (`tools/`), not a Lean proof.
- No better value was found in the literature search; that is not proof that none exists.

## Dead ends

None reported yet.
