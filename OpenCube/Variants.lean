/- Links between variants, so that one result fills several cells of the table. -/
import OpenCube.Solids

namespace OpenCube
namespace Solid
variable {F k : ℕ} [NeZero k] (P : Solid F k) {K L : Set Kind} {d : ℕ}

theorem solved_anti (h : K ⊆ L) : P.solved L ⊆ P.solved K := fun _ hg s hs => hg s (h hs)

/-- A bound that also restores the center marks is a bound for the ordinary puzzle. -/
theorem godLE_of_more_stickers (h : K ⊆ L) {S : Set (State F k)} :
    GodLE (P.solved L) S d → GodLE (P.solved K) S d := GodLE.weaken_goal (P.solved_anti h)

end Solid

/-! ### Cube-only metrics -/

/-- 180-degree turns only. -/
def halfTurn : Set (State 6 4) := {m | ∃ f, m = cube.turn f 2}

/-- Turns of the two opposite faces of axis `a`, by `i` and `j` quarter turns. -/
def axisTurn (a : Fin 3) (i j : Fin 4) : State 6 4 :=
  cube.turn ⟨2 * a, by omega⟩ i * cube.turn ⟨2 * a + 1, by omega⟩ j

/-- Slice-turn metric (STM).  Holding the centers still, a middle-slice turn is the two outer layers
turning together the other way; seen from outside each face, the two directions are opposite. -/
def sliceTurn : Set (State 6 4) := cube.anyTurn ∪ {m | ∃ a j, j ≠ 0 ∧ m = axisTurn a j (-j)}

/-- Axial-turn metric (ATM): everything on one axis at once is one move. -/
def axialTurn : Set (State 6 4) := {m | ∃ a i j, (i, j) ≠ (0, 0) ∧ m = axisTurn a i j}

/-! ### Sanity checks on the definitions -/

/-- Opposite faces of the cube commute. -/
theorem cube_opposite_comm : ∀ a : Fin 3, ∀ i j : Fin 4, ∀ s,
    (cube.turn ⟨2 * a, by omega⟩ i) ((cube.turn ⟨2 * a + 1, by omega⟩ j) s) =
    (cube.turn ⟨2 * a + 1, by omega⟩ j) ((cube.turn ⟨2 * a, by omega⟩ i) s) := by
  decide +kernel

theorem cube_turn_two : ∀ f s, cube.turn f 2 s = cube.turn f 1 (cube.turn f 1 s) := by decide +kernel

/-- A face turn costs at most two quarter turns. -/
theorem anyTurn_within_unit : ∀ t ∈ cube.anyTurn, Within cube.unitTurn 2 t := by
  rintro _ ⟨f, j, hj, rfl⟩
  fin_cases j
  · exact absurd rfl hj
  · exact ⟨[cube.turn f 1], by simpa using ⟨f, Or.inl rfl⟩, by simp, by simp⟩
  · refine ⟨[cube.turn f 1, cube.turn f 1], by simpa using ⟨f, Or.inl rfl⟩, by simp, ?_⟩
    ext1 s; simpa using (cube_turn_two f s).symm
  · exact ⟨[cube.turn f 3], by simpa using ⟨f, Or.inr rfl⟩, by simp, by simp⟩

theorem unitTurn_subset_anyTurn : cube.unitTurn ⊆ cube.anyTurn := by
  rintro _ ⟨f, rfl | rfl⟩
  exacts [⟨f, 1, by decide, rfl⟩, ⟨f, -1, by decide, rfl⟩]

/-- QTM is at most twice HTM, for every choice of stickers. -/
theorem cube_qtm_of_htm {goal : Set (State 6 4)} {d : ℕ} :
    GodLE goal cube.anyTurn d → GodLE goal cube.unitTurn (2 * d) :=
  GodLE.change_metric anyTurn_within_unit
    fun _ h => Subgroup.subset_closure (unitTurn_subset_anyTurn h)

end OpenCube
