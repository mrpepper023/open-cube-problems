# Some Megaminx position needs at least 48 turns

There is a position of the Megaminx that cannot be solved in 47 face turns.

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `dodeca.solved plain` | every corner and edge sticker is home; the marks on the centers are ignored |
| `dodeca.anyTurn` | one move = any turn of one of the 12 faces (72°, 144°, either way): 48 moves |
| every position | `GodLE` ranges over `Subgroup.closure moves`: exactly the positions that turns can reach |

## Known

- The bound is known from counting ([source](https://www.speedsolving.com/wiki/index.php/God's_Algorithm)).
- Proved here. The accepted `Solution.lean` is the worked example for lower bounds by counting.

## Dead ends

- Counting sequences that only look at two neighbouring moves is too coarse: at 47 moves it still allows 6.4 times the number of positions, whatever the order of the faces. The accepted proof keeps the set of redundant faces as a state.
