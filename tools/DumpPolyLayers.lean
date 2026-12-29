/- Prints every block turn of PolyLayers.lean, for tools/compare_polylayers.py. -/
import OpenCube.PolyLayers
open OpenCube.PolyLayers

def showT (s : Tetra.Sticker 5) : String := s!"{s.1.1}{String.join ((List.finRange 4).map fun i => toString (s.1.2 i))}"
def coords : List (Fin 4 → Fin 5) := (List.finRange 625).map fun k => fun i => ⟨k / 5 ^ i.val % 5, Nat.mod_lt _ (by decide)⟩
def stickersT : List (Tetra.Sticker 5) := (List.finRange 4).flatMap fun v =>
  coords.filterMap fun x => if h : Tetra.OnFace (v, x) then some ⟨(v, x), h⟩ else none

def kinds : List (Dodeca.Kind × String) := [(.corner, "corner"), (.wingA, "wingA"), (.wingB, "wingB"),
  (.xcenter, "xcenter"), (.edge, "edge"), (.tcenter, "tcenter")]
def kn (k : Dodeca.Kind) : String := ((kinds.find? fun p => p.1 = k).map (·.2)).getD "?"
def showD (s : Dodeca.Sticker) : String := s!"{kn s.1},{s.2.1},{s.2.2}"
def stickersD : List Dodeca.Sticker := kinds.flatMap fun k =>
  (List.finRange 12).flatMap fun a => (List.finRange 5).map fun i => (k.1, (a, i))

def main : IO Unit := do
  for g in List.finRange 4 do for hi in [0, 1, 2, 3, 4] do for j in [1, 2] do
    IO.println s!"T {g} {hi} {j} : {" ".intercalate (stickersT.map fun s => showT s ++ ">" ++ showT (Tetra.blockTurn g hi j s))}"
  for g in List.finRange 12 do for w in [false, true] do for j in [1, 2, 3, 4] do
    IO.println s!"D {g} {if w then 1 else 0} {j} : {" ".intercalate (stickersD.map fun s => showD s ++ ">" ++ showD (Dodeca.blockTurn g w j s))}"
