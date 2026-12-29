# Does some 3×3×3 position need 19 moves if middle layers count as one?

Count a turn of a middle layer as one move, like a face turn. Is there a position of the 3×3×3 that cannot be solved in 18 moves?

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `cube.solved plain` | every corner and edge sticker is home; the marks on the centers are ignored |
| `sliceTurn` | one move = any turn of one face or of one middle layer (STM); the centers are held still, so a middle-layer turn is written as the two outer layers turning the other way |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- God's number in this metric is 18, 19 or 20 ([source](https://www.speedsolving.com/wiki/index.php/Slice_turn_metric)); 18 is also the conjectured value.
- The upper bound 20 is the one for face turns alone.

## Dead ends

None reported yet.
