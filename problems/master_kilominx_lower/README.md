# Some Master Kilominx position needs at least N moves

Find the largest N for which Lean verifies that some Master Kilominx position needs at least N moves.

This is a **record** problem: replace the `sorry` of `claimedN` by a plain decimal number and prove the theorem for it. Larger is better.

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `Dodeca.colorSolvedUpToRotation Dodeca.masterKilominx` | every sticker is on a face of its own color, with the puzzle held any way round (no fixed centers) |
| `Dodeca.blocks` | one move = turning the outer layer, or the outer two layers together, of one face by any angle (OBTM): 96 moves |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- At least 95, by counting move sequences up to the order of commuting turns. That count is a computation (`tools/`), not a Lean proof. The same value is reported [here](https://www.speedsolving.com/wiki/index.php/God's_Algorithm).
- No better value was found in the literature search; that is not proof that none exists.

## Dead ends

None reported yet.
