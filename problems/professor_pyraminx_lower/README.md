# Some Professor Pyraminx position needs at least N moves

Find the largest N for which Lean verifies that some Professor Pyraminx position needs at least N moves.

This is a **record** problem: replace the `sorry` of `claimedN` by a plain decimal number and prove the theorem for it. Larger is better.

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `Tetra.colorSolved 5` | every sticker except those of the four tips is on a face of its own color |
| `Tetra.blocks 5` | one move = turning the outer 2, 3 or 4 layers at one vertex by a third either way (OBTM): 24 moves; the tips alone do not count |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- At least 25, by counting move sequences up to the order of commuting turns. That count is a computation (`tools/`), not a Lean proof.
- No better value was found in the literature search; that is not proof that none exists.

## Dead ends

None reported yet.
