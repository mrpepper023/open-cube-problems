# Open cube problems

Questions about twisty puzzles, stated in Lean 4, for people who want to try them with a proof assistant or an LLM. A proof counts when Lean accepts it; a person then checks that the statement means what it should and that the result is new.

| Problem | Type |
|---|---|
| [The edges of the Pyraminx need at most 9 turns](problems/pyraminx_edges_9) | example |
| [Some Megaminx position needs at least 48 turns](problems/megaminx_ge_48) | practice |
| [God's number of the Pyraminx is 11](problems/pyraminx_11) | practice |
| [Solve every Megaminx in at most N turns](problems/megaminx_upper) | record |
| [Solve every Kilominx in at most N turns](problems/kilominx_upper) | record |
| [Some Kilominx position needs at least N turns](problems/kilominx_lower) | record |
| [Solve every Professor Pyraminx in at most N moves](problems/professor_pyraminx_upper) | record |
| [Some Professor Pyraminx position needs at least N moves](problems/professor_pyraminx_lower) | record |
| [Solve every Master Kilominx in at most N moves](problems/master_kilominx_upper) | record |
| [Some Master Kilominx position needs at least N moves](problems/master_kilominx_lower) | record |
| [Solve every Gigaminx in at most N moves](problems/gigaminx_upper) | record |
| [Some Gigaminx position needs at least N moves](problems/gigaminx_lower) | record |
| [Walk through every position of the 3×3×3 exactly once](problems/cube_hamilton_laceable) | open |
| [Can every 3×3×3 be solved in 19 moves if middle layers count as one?](problems/cube_stm_le_19) | open |
| [Does some 3×3×3 position need 19 moves if middle layers count as one?](problems/cube_stm_ge_19) | open |
| [Prove that every 3×3×3 can be solved in N face turns](problems/cube_htm_upper) | record |
| [Prove that some 3×3×3 position needs N face turns](problems/cube_htm_lower) | record |
| [Prove that every 3×3×3 can be solved in N quarter turns](problems/cube_qtm_upper) | record |
| [Prove that some 3×3×3 position needs N quarter turns](problems/cube_qtm_lower) | record |

- **example**, **practice**: the answer is known. Two of them come with an accepted proof to learn from.
- **record**: you choose the number and prove it. Better numbers replace older ones.
- **open**: no answer was found when the literature was last checked (`literatureChecked` in `problem.json`). Check again before you start; things move quickly.

## What counts

`lake comparator` must accept the proof: the statement unchanged, no `sorry`, and no axioms other than `propext`, `Classical.choice` and `Quot.sound`. That excludes `native_decide`. The check has to finish on one standard GitHub Actions runner (4 cores, 16 GB of memory) within 180 minutes.

## Try a problem

You need [Lean](https://lean-lang.org/install/), Python 3 and about 12 GB of disk space.

```bash
lake exe cache get                                    # prebuilt Mathlib; never build it from source
lake build problems.megaminx_upper.Solution           # does it compile?  (`sorry` still passes here)
python3 tools/judge.py check megaminx-upper           # the real check; needs bubblewrap, so Linux
```

Each folder in `problems/` has a `README.md` (what the statement says, what is known, dead ends), the fixed statement `Challenge.lean`, and `Solution.lean`, where your proof goes. Without Linux, add `--no-sandbox` to check your own files.

See [CONTRIBUTING.md](CONTRIBUTING.md) for sending a proof or a dead end.

## The library

| File | Contents |
|---|---|
| `OpenCube/Basic.lean` | Stickers, turns, metrics, goals, `GodLE goal moves d` ("every position reaches the goal in at most d moves"), proofs in stages |
| `OpenCube/Solids.lean` | Cube, Pyraminx, Megaminx and Kilominx |
| `OpenCube/PolyLayers.lean` | Professor Pyraminx, Master Kilominx, Gigaminx |
| `OpenCube/Variants.lean` | Slice and axial metrics of the cube, links between metrics |
| `OpenCube/Statements.lean` | The remaining words used in the statements |
| `OpenCube/Certificate.lean`, `PyraminxEdges.lean` | Upper bounds from a table checked by the kernel, with an example |
| `OpenCube/Counting.lean`, `MegaminxLower.lean` | Lower bounds by counting, with an example |

`tools/` has an independent Python model of the same puzzles. `check_orders.py` compares the number of positions with the published values, and `compare_lean.py` and `compare_polylayers.py` compare every Lean turn with the model.

## If a statement is wrong

Please open an issue. A posted statement is never edited in place: a corrected one gets a new `statementVersion`, and proofs of the old one stay in the history.

## Licence

Lean code, tools and proofs: [Apache-2.0](LICENSE). Explanatory text (the `README.md` files and `CONTRIBUTING.md`): [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
