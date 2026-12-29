# Walk through every position of the 3×3×3 exactly once

Take two positions of the 3×3×3 that are an odd number of quarter turns apart. Is there always a walk by quarter turns from one to the other that visits every position exactly once?

## What the Lean statement says

| Lean | Meaning |
|---|---|
| `HamiltonPath plain cube.unitTurn a b` | a list of positions from `a` to `b`, each one quarter turn from the last, that meets every reachable position exactly once |
| `plain` | positions, the end point included, are compared on corners and edges; the marks on the centers are ignored |
| `Odd w.length` | a quarter turn changes the parity of the corners and the number of positions is even, so a walk through all of them has an odd number of steps; endpoints an even number apart are impossible |

## Known

- The 2×2×2 is proved ([source](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FUN.2026.38)).
- For the 3×3×3 only a closed tour through all positions is known; the same paper calls that much weaker than joining any two positions.
- No solution was found.

## Dead ends

None reported yet.
