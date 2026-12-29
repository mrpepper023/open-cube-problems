/-
Layered tetrahedra (Professor Pyraminx) and dodecahedra (Master Kilominx, Gigaminx).
`tools/polylayers.py` is the same model in Python.

As on the N×N×N cubes, a block turn is a turn of the whole solid applied to the stickers in the
outermost layers of one axis, so the only things to audit are the turns and the layer numbers.
-/
import OpenCube.Solids

namespace OpenCube.PolyLayers

section
variable {X : Type*} (r : Equiv.Perm X) (p : X → Prop) [DecidablePred p] (h : ∀ x, p (r x) ↔ p x)

/-- `r ^ j` on the stickers in `p`, which `r` maps to itself; the others stay. -/
def blockOf (j : ℕ) : Equiv.Perm X := Equiv.Perm.ofSubtype (r.subtypePerm h ^ j)
end

/-! ### Tetrahedra

A sticker `(v, x)` lies on the face opposite vertex `v`.  `x g` is its distance, in layers, from the
face opposite `g`: `0` on that face, `n - 1` at the tip `g`.  The three free coordinates add up to
`n - 1` on triangles pointing up and to `n - 2` on those pointing down. -/

namespace Tetra
variable {n : ℕ}

abbrev Cell (n : ℕ) := Fin 4 × (Fin 4 → Fin n)

def OnFace (c : Cell n) : Prop :=
  (c.2 c.1).val = 0 ∧ ((∑ i, (c.2 i).val) + 1 = n ∨ (∑ i, (c.2 i).val) + 2 = n)

instance : DecidablePred (OnFace (n := n)) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

abbrev Sticker (n : ℕ) := {c : Cell n // OnFace c}

def spinTable : Fin 4 → Fin 4 → Fin 4 := ![![0, 2, 3, 1], ![3, 1, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3]]

/-- A third of a turn about vertex `g`, on the vertices. -/
def spinV (g : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := spinTable g
  invFun i := spinTable g (spinTable g i)
  left_inv := by revert g; decide
  right_inv := by revert g; decide

theorem spinV_self : ∀ g, spinV g g = g := by decide

def spinCell (g : Fin 4) : Equiv.Perm (Cell n) :=
  Equiv.prodCongr (spinV g) (Equiv.arrowCongr (spinV g) (Equiv.refl _))

theorem spinCell_onFace (g : Fin 4) (c : Cell n) : OnFace (spinCell g c) ↔ OnFace c := by
  have h : ∑ i, (((spinCell g c).2 i).val) = ∑ i, (c.2 i).val :=
    Equiv.sum_comp (spinV g).symm fun i => (c.2 i).val
  have h' : (spinCell g c).2 (spinCell g c).1 = c.2 c.1 := by simp [spinCell]
  unfold OnFace; rw [h, h']

/-- The whole tetrahedron turned about vertex `g`. -/
def spin (g : Fin 4) : Equiv.Perm (Sticker n) := (spinCell g).subtypePerm (spinCell_onFace g)

/-- Layer seen from vertex `g`: `0` is the tip, `n - 1` the opposite face. -/
def layer (g : Fin 4) (s : Sticker n) : ℕ := n - 1 - (s.1.2 g).val

theorem layer_spin (g : Fin 4) (s : Sticker n) : layer g (spin g s) = layer g s := by
  have : (spinV g).symm g = g := by rw [Equiv.symm_apply_eq, spinV_self]
  simp [layer, spin, spinCell, this]

/-- Turn the layers `0..hi` seen from vertex `g` by `j` thirds. -/
def blockTurn (g : Fin 4) (hi j : ℕ) : Equiv.Perm (Sticker n) :=
  blockOf (spin g) (fun s => layer g s ≤ hi) (fun s => by rw [layer_spin]) j

/-- Every block of outer layers that is more than the tip and less than the whole counts as one
move.  Turning all layers but the last is turning the opposite face the other way, up to a turn of
the whole puzzle. -/
def blocks (n : ℕ) : Set (Equiv.Perm (Sticker n)) :=
  {m | ∃ (g : Fin 4) (hi j : ℕ), 1 ≤ hi ∧ hi + 1 < n ∧ (j = 1 ∨ j = 2) ∧ m = blockTurn g hi j}

/-- A sticker of one of the four tips. -/
def IsTip (s : Sticker n) : Prop := ∃ g, layer g s = 0

/-- Every sticker is on a face of its own color; the tips, which turn on their own, are left out.
The pieces next to the tips never change places, so the puzzle has a fixed frame. -/
def colorSolved (n : ℕ) : Set (Equiv.Perm (Sticker n)) := {g | ∀ s, ¬ IsTip s → (g s).1.1 = s.1.1}

end Tetra

/-! ### Dodecahedra with 4 or 5 layers

Each kind of sticker has exactly one sticker for each dart `d = (f, i)` and lies on face `f`:
* `corner`, `edge`: as in `Basic.lean`
* `wingA`, `wingB`: next to the start and to the end of the edge `d`
* `xcenter`: inside `f`, next to the corner where `d` starts
* `tcenter`: inside `f`, next to the middle of the edge `d` -/

namespace Dodeca

inductive Kind
  | corner | wingA | wingB | xcenter | edge | tcenter
  deriving DecidableEq, Fintype

abbrev Sticker := Kind × Dart 12 5

/-- Turning about face `g` sends dart `(a, i)` to `spinTable g a` moved on by `i`. -/
def spinTable : Fin 12 → Fin 12 → Fin 12 × Fin 5 :=
  ![![(0, 1), (2, 0), (3, 0), (4, 0), (5, 0), (1, 0), (7, 0), (8, 0), (9, 0), (10, 0), (6, 0), (11, 4)],
    ![(5, 4), (1, 1), (0, 4), (4, 4), (9, 4), (10, 0), (2, 1), (3, 0), (8, 4), (11, 0), (6, 1), (7, 2)],
    ![(1, 3), (6, 0), (2, 1), (0, 0), (5, 4), (10, 4), (7, 1), (3, 1), (4, 0), (9, 4), (11, 4), (8, 3)],
    ![(2, 2), (6, 4), (7, 0), (3, 1), (0, 1), (1, 4), (11, 3), (8, 1), (4, 1), (5, 0), (10, 4), (9, 4)],
    ![(3, 1), (2, 4), (7, 4), (8, 0), (4, 1), (0, 2), (6, 4), (11, 2), (9, 1), (5, 1), (1, 0), (10, 0)],
    ![(4, 0), (0, 3), (3, 4), (8, 4), (9, 0), (5, 1), (2, 0), (7, 4), (11, 1), (10, 1), (1, 1), (6, 1)],
    ![(5, 3), (10, 0), (1, 1), (0, 4), (4, 4), (9, 4), (6, 1), (2, 1), (3, 0), (8, 4), (11, 0), (7, 3)],
    ![(1, 2), (10, 4), (6, 0), (2, 1), (0, 0), (5, 4), (11, 4), (7, 1), (3, 1), (4, 0), (9, 4), (8, 4)],
    ![(2, 1), (1, 4), (6, 4), (7, 0), (3, 1), (0, 1), (10, 4), (11, 3), (8, 1), (4, 1), (5, 0), (9, 0)],
    ![(3, 0), (0, 2), (2, 4), (7, 4), (8, 0), (4, 1), (1, 0), (6, 4), (11, 2), (9, 1), (5, 1), (10, 1)],
    ![(4, 4), (5, 1), (0, 3), (3, 4), (8, 4), (9, 0), (1, 1), (2, 0), (7, 4), (11, 1), (10, 1), (6, 2)],
    ![(0, 4), (5, 0), (1, 0), (2, 0), (3, 0), (4, 0), (10, 0), (6, 0), (7, 0), (8, 0), (9, 0), (11, 1)]]

def spinFun (g : Fin 12) (d : Dart 12 5) : Dart 12 5 := Dart.shift (spinTable g d.1) d.2

/-- The turn goes one step around `g` and respects neighbours; this determines it. -/
theorem spin_ok : ∀ g, spinFun g (g, 0) = (g, 1) ∧ (∀ d, spinFun g (d.shift 1) = (spinFun g d).shift 1) ∧
    ∀ d, spinFun g (dodeca.twin d) = dodeca.twin (spinFun g d) := by decide +kernel

theorem spin_five : ∀ g d, spinFun g (spinFun g (spinFun g (spinFun g (spinFun g d)))) = d := by
  decide +kernel

/-- The whole dodecahedron turned one step about face `g`. -/
def spinD (g : Fin 12) : Equiv.Perm (Dart 12 5) where
  toFun := spinFun g
  invFun d := spinFun g (spinFun g (spinFun g (spinFun g d)))
  left_inv := spin_five g
  right_inv := spin_five g

def spin (g : Fin 12) : Equiv.Perm Sticker := Equiv.prodCongr (Equiv.refl _) (spinD g)

/-- The faces across the edge `d`, at its start and at its end. -/
def across (d : Dart 12 5) : Fin 12 := (dodeca.twin d).1
def atStart (d : Dart 12 5) : Fin 12 := (dodeca.twin (d.shift (-1))).1
def atEnd (d : Dart 12 5) : Fin 12 := (dodeca.twin (d.shift 1)).1

/-- The faces whose outermost layer contains the sticker. -/
def outer : Sticker → List (Fin 12)
  | (.corner, d) => [d.1, across d, atStart d]
  | (.wingA, d) | (.wingB, d) | (.edge, d) => [d.1, across d]
  | (.xcenter, d) | (.tcenter, d) => [d.1]

/-- The faces whose second layer contains the sticker. -/
def second : Sticker → List (Fin 12)
  | (.corner, _) | (.edge, _) => []
  | (.wingA, d) => [atStart d]
  | (.wingB, d) => [atEnd d]
  | (.xcenter, d) => [across d, atStart d]
  | (.tcenter, d) => [across d]

/-- In the outer layer of `g`, or in the outer two when `wide`. -/
def InBlock (g : Fin 12) (wide : Bool) (s : Sticker) : Prop := g ∈ outer s ∨ wide = true ∧ g ∈ second s

instance (g : Fin 12) (wide : Bool) : DecidablePred (InBlock g wide) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

theorem inBlock_spin : ∀ g w s, InBlock g w (spin g s) ↔ InBlock g w s := by decide +kernel

/-- Turn the outer layer of face `g`, or the outer two together, by `j` steps. -/
def blockTurn (g : Fin 12) (wide : Bool) (j : ℕ) : Equiv.Perm Sticker :=
  blockOf (spin g) (InBlock g wide) (inBlock_spin g wide) j

/-- One move: one face, one or two layers, any angle. -/
def blocks : Set (Equiv.Perm Sticker) :=
  {m | ∃ (g : Fin 12) (wide : Bool) (j : Fin 5), j ≠ 0 ∧ m = blockTurn g wide j}

/-- The stickers of the Master Kilominx (4 layers).  The Gigaminx (5 layers) has every kind; its
twelve fixed centers are not listed because no block turn moves them. -/
def masterKilominx : Set Kind := {.corner, .wingA, .wingB, .xcenter}

/-- Every sticker whose kind is in `K` is on a face of its own color. -/
def colorSolved (K : Set Kind) : Set (Equiv.Perm Sticker) := {g | ∀ s : Sticker, s.1 ∈ K → (g s).2.1 = s.2.1}

/-- As `colorSolved`, but the puzzle may be held any way round (no fixed centers). -/
def colorSolvedUpToRotation (K : Set Kind) : Set (Equiv.Perm Sticker) :=
  {g | ∃ φ : Equiv.Perm (Dart 12 5), (∀ d, φ (d.shift 1) = (φ d).shift 1) ∧
    (∀ d, φ (dodeca.twin d) = dodeca.twin (φ d)) ∧ ∀ s : Sticker, s.1 ∈ K → (g s).2.1 = (φ s.2).1}

/-! The new definition agrees with `Basic.lean` where both apply: turning the outer layer moves
corners and edges exactly as on the Megaminx. -/

def oldKind : Kind → Option OpenCube.Kind
  | .corner => some .corner
  | .edge => some .edge
  | _ => none

theorem agrees_with_megaminx : ∀ g (s : Sticker) κ, oldKind s.1 = some κ →
    (κ, (if InBlock g false s then spin g s else s).2) = dodeca.turn g 1 (κ, s.2) := by
  decide +kernel

end Dodeca

end OpenCube.PolyLayers
