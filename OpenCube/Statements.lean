/- What the problem statements in `problems/` are made of, beyond the puzzles and metrics. -/
import OpenCube.Variants

namespace OpenCube.Problems
open Kind

/-- Ordinary stickers; `super` also asks for the center marks. -/
abbrev plain : Set Kind := {corner, edge}
abbrev super : Set Kind := Set.univ

/-- A QTM upper bound is an HTM upper bound. -/
theorem htm_of_qtm {d : ℕ} : GodLE (cube.solved plain) cube.unitTurn d →
    GodLE (cube.solved plain) cube.anyTurn d :=
  GodLE.more_moves unitTurn_subset_anyTurn fun t ht =>
    (anyTurn_within_unit t ht).mem_closure

/-- An HTM lower bound is a QTM lower bound. -/
theorem qtm_lower_of_htm_lower {d : ℕ} : ¬ GodLE (cube.solved plain) cube.anyTurn d →
    ¬ GodLE (cube.solved plain) cube.unitTurn d :=
  mt htm_of_qtm

/-- `x` and `y` look the same on the stickers whose kind is in `K`. -/
def SameOn {F k : ℕ} (K : Set Kind) (x y : State F k) : Prop :=
  ∀ s : Sticker F k, s.1 ∈ K → x s = y s

/-- A walk by moves of `S` from `a` to `b` through every position exactly once.  Positions, the end
point included, are compared on the stickers in `K` only. -/
def HamiltonPath {F k : ℕ} [NeZero k] (K : Set Kind) (S : Set (State F k)) (a b : State F k) : Prop :=
  ∃ p : List (State F k), p.head? = some a ∧ (∃ z, p.getLast? = some z ∧ SameOn K z b) ∧
    p.IsChain (fun x y => ∃ m ∈ S, y = m * x) ∧
    p.Pairwise (fun x y => ¬ SameOn K x y) ∧
    ∀ g ∈ Subgroup.closure S, ∃ x ∈ p, SameOn K x g

end OpenCube.Problems
