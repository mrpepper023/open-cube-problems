/- The Megaminx needs at least 48 turns: there are more positions than normal forms of 47 turns.
The numbers come from `MegaminxLowerData.lean`; the kernel checks all of them. -/
import OpenCube.Counting
import OpenCube.MegaminxLowerData

namespace OpenCube.MegaminxLower
open Counting Equiv

/-! ### Stickers and moves as numbers -/

def idx (s : Sticker 12 5) : ℕ :=
  (match s.1 with | .corner => 0 | .edge => 60 | .center => 120) + 5 * s.2.1.val + s.2.2.val

theorem idx_inj : Function.Injective idx := by
  rintro ⟨κ, ⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨κ', ⟨a', ha'⟩, ⟨b', hb'⟩⟩ h
  cases κ <;> cases κ' <;> simp only [idx] at h <;>
    first
    | (exfalso; omega)
    | (obtain rfl : a = a' := by omega
       obtain rfl : b = b' := by omega
       rfl)

def stk (n : ℕ) : Sticker 12 5 :=
  (if n < 60 then .corner else .edge, (⟨n % 60 / 5, by omega⟩, ⟨n % 5, by omega⟩))

theorem idx_stk {n : ℕ} (h : n < 120) : idx (stk n) = n := by
  unfold stk idx; by_cases h' : n < 60 <;> simp [h'] <;> omega

def mv (m : Fin 48) : State 12 5 := dodeca.turn ⟨m / 4, by omega⟩ ⟨m % 4 + 1, by omega⟩

/-- Move `m` on sticker numbers. -/
def look (m x : ℕ) : ℕ := digit 8 (mData.get m) x

theorem idx_mv : ∀ m : Fin 48, ∀ s, idx (mv m s) = look m (idx s) := by decide +kernel

/-! ### Words: six bits to a move, first move lowest, `0` ends the word -/

def act : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | n + 1, w, x => bif Nat.beq w 0 then x else act n (w / 64) (look (w % 64 - 1) x)

def elt : ℕ → ℕ → State 12 5
  | 0, _ => 1
  | n + 1, w => bif Nat.beq w 0 then 1 else
      elt n (w / 64) * (if h : w % 64 - 1 < 48 then mv ⟨w % 64 - 1, h⟩ else 1)

/-- Every digit of the word is a move. -/
def good : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, w => bif Nat.beq w 0 then true else Nat.blt (w % 64 - 1) 48 && good n (w / 64)

theorem idx_elt : ∀ n w, good n w = true → ∀ s, idx (elt n w s) = act n w (idx s)
  | 0, _, _, _ => rfl
  | n + 1, w, h, s => by
    unfold elt act
    unfold good at h
    cases hw : Nat.beq w 0
    · simp only [hw, cond_false, Bool.and_eq_true] at h ⊢
      have hlt : w % 64 - 1 < 48 := Nat.le_of_ble_eq_true h.1
      rw [Perm.mul_apply, idx_elt n _ h.2, dif_pos hlt, idx_mv]
    · rfl

theorem mv_mem (m : Fin 48) : mv m ∈ dodeca.anyTurn := by
  refine ⟨_, _, ?_, rfl⟩
  intro h
  simpa using congrArg Fin.val h

theorem elt_mem : ∀ n w, elt n w ∈ Subgroup.closure dodeca.anyTurn
  | 0, _ => one_mem _
  | n + 1, w => by
    unfold elt
    cases Nat.beq w 0
    · refine mul_mem (elt_mem n _) ?_
      split_ifs with h
      exacts [Subgroup.subset_closure (mv_mem _), one_mem _]
    · exact one_mem _

/-! ### One level of the base -/

def incr : List ℕ → Bool
  | a :: b :: l => Nat.blt a b && incr (b :: l)
  | _ => true

theorem incr_pairwise : ∀ l, incr l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [incr, Bool.and_eq_true] at h
    have hab : a < b := Nat.le_of_ble_eq_true h.1
    have ih := incr_pairwise (b :: l) h.2
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih⟩
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [hab, hab.trans ((List.pairwise_cons.mp ih).1 x hx)]

/-- The words fix the base stickers before number `i` and send that one to different places. -/
def level (i : ℕ) (L : List ℕ) : Bool :=
  L.all (fun w => good 50 w && (bases.take i).all fun p => Nat.beq (act 50 w p) p) &&
    incr (L.map fun w => act 50 w (bases.getD i 0))

theorem bases_lt : ∀ b ∈ bases, b < 120 := by decide +kernel

theorem step (i : ℕ) (L : List ℕ) (h : level i L = true) (hi : i < bases.length) {n : ℕ}
    (hb : Big (Subgroup.closure dodeca.anyTurn) ((bases.take (i + 1)).map stk)
      ((bases.drop (i + 1)).map stk) n) :
    Big (Subgroup.closure dodeca.anyTurn) ((bases.take i).map stk) ((bases.drop i).map stk)
      (L.length * n) := by
  simp only [level, Bool.and_eq_true, List.all_eq_true] at h
  have hbi : bases[i] < 120 := bases_lt _ (List.getElem_mem hi)
  rw [List.drop_eq_getElem_cons hi, List.map_cons, ← List.length_map (f := elt 50) (as := L)]
  refine Big.cons (L.map (elt 50)) ?_ ?_ ?_
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    refine ⟨elt_mem _ _, fun x hx => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have := Nat.eq_of_beq_eq_true ((h.1 w hw).2 p hp)
    apply idx_inj
    rw [idx_elt _ _ (h.1 w hw).1, idx_stk (bases_lt p (List.mem_of_mem_take hp)), this]
  · refine List.Nodup.of_map idx ?_
    have h2 := (incr_pairwise _ h.2).imp (fun h => Nat.ne_of_lt h)
    rw [List.map_map, List.map_map]
    refine (List.map_congr_left fun w hw => ?_) ▸ h2
    simp [idx_elt _ _ (h.1 w hw).1, idx_stk hbi, List.getElem?_eq_getElem hi]
  · have e : bases.take (i + 1) = bases.take i ++ [bases[i]] := by
      rw [List.take_succ, List.getElem?_eq_getElem hi]; rfl
    rwa [e, List.map_append] at hb

theorem l0 : level 0 w0 = true := by decide +kernel
theorem l1 : level 1 w1 = true := by decide +kernel
theorem l2 : level 2 w2 = true := by decide +kernel
theorem l3 : level 3 w3 = true := by decide +kernel
theorem l4 : level 4 w4 = true := by decide +kernel
theorem l5 : level 5 w5 = true := by decide +kernel
theorem l6 : level 6 w6 = true := by decide +kernel
theorem l7 : level 7 w7 = true := by decide +kernel
theorem l8 : level 8 w8 = true := by decide +kernel
theorem l9 : level 9 w9 = true := by decide +kernel
theorem l10 : level 10 w10 = true := by decide +kernel
theorem l11 : level 11 w11 = true := by decide +kernel
theorem l12 : level 12 w12 = true := by decide +kernel
theorem l13 : level 13 w13 = true := by decide +kernel
theorem l14 : level 14 w14 = true := by decide +kernel
theorem l15 : level 15 w15 = true := by decide +kernel
theorem l16 : level 16 w16 = true := by decide +kernel
theorem l17 : level 17 w17 = true := by decide +kernel
theorem l18 : level 18 w18 = true := by decide +kernel
theorem l19 : level 19 w19 = true := by decide +kernel
theorem l20 : level 20 w20 = true := by decide +kernel
theorem l21 : level 21 w21 = true := by decide +kernel
theorem l22 : level 22 w22 = true := by decide +kernel
theorem l23 : level 23 w23 = true := by decide +kernel
theorem l24 : level 24 w24 = true := by decide +kernel
theorem l25 : level 25 w25 = true := by decide +kernel
theorem l26 : level 26 w26 = true := by decide +kernel
theorem l27 : level 27 w27 = true := by decide +kernel
theorem l28 : level 28 w28 = true := by decide +kernel
theorem l29 : level 29 w29 = true := by decide +kernel
theorem l30 : level 30 w30 = true := by decide +kernel
theorem l31 : level 31 w31 = true := by decide +kernel
theorem l32 : level 32 w32 = true := by decide +kernel
theorem l33 : level 33 w33 = true := by decide +kernel
theorem l34 : level 34 w34 = true := by decide +kernel
theorem l35 : level 35 w35 = true := by decide +kernel
theorem l36 : level 36 w36 = true := by decide +kernel
theorem l37 : level 37 w37 = true := by decide +kernel
theorem l38 : level 38 w38 = true := by decide +kernel
theorem l39 : level 39 w39 = true := by decide +kernel
theorem l40 : level 40 w40 = true := by decide +kernel
theorem l41 : level 41 w41 = true := by decide +kernel
theorem l42 : level 42 w42 = true := by decide +kernel
theorem l43 : level 43 w43 = true := by decide +kernel
theorem l44 : level 44 w44 = true := by decide +kernel
theorem l45 : level 45 w45 = true := by decide +kernel
theorem l46 : level 46 w46 = true := by decide +kernel
theorem l47 : level 47 w47 = true := by decide +kernel

/-- 20!/2 · 3^19 · 30!/2 · 2^29 positions. -/
theorem positions : Big (Subgroup.closure dodeca.anyTurn) [] (bases.map stk)
    (Nat.factorial 20 / 2 * 3 ^ 19 * (Nat.factorial 30 / 2 * 2 ^ 29)) := by
  have h := Big.nil (Subgroup.closure dodeca.anyTurn) (bases.map stk)
  replace h := step 47 w47 l47 (by decide) h
  replace h := step 46 w46 l46 (by decide) h
  replace h := step 45 w45 l45 (by decide) h
  replace h := step 44 w44 l44 (by decide) h
  replace h := step 43 w43 l43 (by decide) h
  replace h := step 42 w42 l42 (by decide) h
  replace h := step 41 w41 l41 (by decide) h
  replace h := step 40 w40 l40 (by decide) h
  replace h := step 39 w39 l39 (by decide) h
  replace h := step 38 w38 l38 (by decide) h
  replace h := step 37 w37 l37 (by decide) h
  replace h := step 36 w36 l36 (by decide) h
  replace h := step 35 w35 l35 (by decide) h
  replace h := step 34 w34 l34 (by decide) h
  replace h := step 33 w33 l33 (by decide) h
  replace h := step 32 w32 l32 (by decide) h
  replace h := step 31 w31 l31 (by decide) h
  replace h := step 30 w30 l30 (by decide) h
  replace h := step 29 w29 l29 (by decide) h
  replace h := step 28 w28 l28 (by decide) h
  replace h := step 27 w27 l27 (by decide) h
  replace h := step 26 w26 l26 (by decide) h
  replace h := step 25 w25 l25 (by decide) h
  replace h := step 24 w24 l24 (by decide) h
  replace h := step 23 w23 l23 (by decide) h
  replace h := step 22 w22 l22 (by decide) h
  replace h := step 21 w21 l21 (by decide) h
  replace h := step 20 w20 l20 (by decide) h
  replace h := step 19 w19 l19 (by decide) h
  replace h := step 18 w18 l18 (by decide) h
  replace h := step 17 w17 l17 (by decide) h
  replace h := step 16 w16 l16 (by decide) h
  replace h := step 15 w15 l15 (by decide) h
  replace h := step 14 w14 l14 (by decide) h
  replace h := step 13 w13 l13 (by decide) h
  replace h := step 12 w12 l12 (by decide) h
  replace h := step 11 w11 l11 (by decide) h
  replace h := step 10 w10 l10 (by decide) h
  replace h := step 9 w9 l9 (by decide) h
  replace h := step 8 w8 l8 (by decide) h
  replace h := step 7 w7 l7 (by decide) h
  replace h := step 6 w6 l6 (by decide) h
  replace h := step 5 w5 l5 (by decide) h
  replace h := step 4 w4 l4 (by decide) h
  replace h := step 3 w3 l3 (by decide) h
  replace h := step 2 w2 l2 (by decide) h
  replace h := step 1 w1 l1 (by decide) h
  replace h := step 0 w0 l0 (by decide) h
  exact Eq.subst (motive := fun n => Big _ [] (bases.map stk) n) (by decide +kernel) h

/-! ### Normal forms -/

theorem turn_pow : ∀ f j s, dodeca.turn f j s = ((dodeca.turn f 1 : State 12 5) ^ j.val) s := by
  decide +kernel

/-- Faces with no common edge. -/
def comm (f g : Fin 12) : Bool := f != g && (List.finRange 5).all fun i => (dodeca.twin (f, i)).1 != g

theorem comm_one : ∀ f g, comm f g = true → ∀ s,
    dodeca.turn f 1 (dodeca.turn g 1 s) = dodeca.turn g 1 (dodeca.turn f 1 s) := by decide +kernel

theorem turn_add : ∀ f i j s, dodeca.turn f i (dodeca.turn f j s) = dodeca.turn f (i + j) s := by
  decide +kernel

theorem turns : Turns (G := State 12 5) dodeca.turn comm where
  zero f := Equiv.ext fun s => by rw [turn_pow]; rfl
  add f i j := Equiv.ext fun s => turn_add f i j s
  comm f g h i j := by
    rw [Equiv.ext (turn_pow f i), Equiv.ext (turn_pow g j)]
    exact Commute.pow_pow (Equiv.ext fun s => comm_one f g h s) _ _

def forbidden (s : Fin 47) (f : Fin 12) : Bool := digit 1 (forb.get s) f == 1

def nextState (s : Fin 47) (f : Fin 12) : Fin 47 := Fin.ofNat 47 (digit 6 (next.get s) f)

def automaton : Automaton 12 47 comm where
  start := 0
  forb := forbidden
  next := nextState
  start_ok := by decide +kernel
  next_ok := by decide +kernel

/-- One round of the recursion for the number of normal forms, on a list of 47 numbers. -/
def round (v : List ℕ) : List ℕ := (List.finRange 47).map fun s =>
  1 + ((List.finRange 12).map fun f => bif forbidden s f then 0 else 4 * v.getD (nextState s f) 0).sum

def counts : ℕ → List ℕ
  | 0 => List.replicate 47 1
  | n + 1 => round (counts n)

theorem few : ∃ W : Finset (List (Move 12 5)), W.card ≤ (counts 47).getD 0 0 ∧
    ∀ w, Normal automaton automaton.start w → w.length ≤ 47 → w ∈ W := by
  refine card_normal_le automaton (fun n s => (counts n).getD s 0) ?_ ?_ 47 0
  · decide +kernel
  · intro n s
    apply le_of_eq
    simp only [counts, round, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by simp)]
    simp [Fin.sum_univ_def, automaton, Bool.cond_eq_ite]
    rfl

theorem fewer : (counts 47).getD 0 0 <
    Nat.factorial 20 / 2 * 3 ^ 19 * (Nat.factorial 30 / 2 * 2 ^ 29) := by decide +kernel

/-- Some position of the Megaminx needs at least 48 turns. -/
theorem megaminx_ge_48 : ¬ GodLE (dodeca.solved {.corner, .edge}) dodeca.anyTurn 47 := by
  obtain ⟨W, hW, hmem⟩ := few
  refine not_godLE turns automaton rfl ?_ positions W hmem (hW.trans_lt fewer)
  intro g hg b hb
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hb
  refine hg _ ?_
  unfold stk
  by_cases h : n < 60 <;> simp [h]

end OpenCube.MegaminxLower
