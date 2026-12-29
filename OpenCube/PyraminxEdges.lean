/- Worked example: the edges of the Pyraminx can always be solved in at most 9 turns. -/
import OpenCube.PyraminxEdgesData

namespace OpenCube.PyraminxEdges

def idx (s : Sticker 4 3) : ℕ :=
  (match s.1 with | .corner => 0 | .edge => 12 | .center => 24) + 3 * s.2.1.val + s.2.2.val

def edges : List (Sticker 4 3) :=
  (List.finRange 4).flatMap fun a => (List.finRange 3).map fun i => (.edge, (a, i))

def code (g : State 4 3) : List ℕ := edges.map fun s => idx (g s)

def mv (m : Fin 8) : State 4 3 := tetra.turn ⟨m / 2, by omega⟩ ⟨m % 2 + 1, by omega⟩

def step (m : Fin 8) (v : List ℕ) : List ℕ := v.map fun x => digit 6 (mData m) x

def unpack (x : ℕ) : List ℕ := (List.range 12).map (digit 6 x)
def V (i : ℕ) : List ℕ := unpack (vData.entry 72 32 i)
def T (i : ℕ) (m : Fin 8) : ℕ := tData.entry 14 128 (8 * i + m)
def D (i : ℕ) : ℕ := dData.entry 4 128 i

theorem idx_mv : ∀ m s, idx (mv m s) = digit 6 (mData m) (idx s) := by decide +kernel

theorem idx_inj : ∀ s t : Sticker 4 3, idx s = idx t → s = t := by decide +kernel

/-- Everything there is to check about row `i`. -/
def row (i : ℕ) : Bool :=
  Nat.ble 11520 i ||
  (let v := V i
   (List.finRange 8).all (fun m => Nat.blt (T i m) 11520 && (V (T i m) == step m v)) &&
   Nat.ble (D i) 9 &&
   (if Nat.beq (D i) 0 then v == edges.map idx
    else (List.finRange 8).any fun m => Nat.blt (D (T i m)) (D i)))

/-! The whole computation: 11,520 rows in blocks of 256.  One theorem per block keeps the kernel's
memory small and lets the blocks be checked in parallel. -/
theorem r0 : allFrom row 8 0 = true := by decide +kernel
theorem r1 : allFrom row 8 256 = true := by decide +kernel
theorem r2 : allFrom row 8 512 = true := by decide +kernel
theorem r3 : allFrom row 8 768 = true := by decide +kernel
theorem r4 : allFrom row 8 1024 = true := by decide +kernel
theorem r5 : allFrom row 8 1280 = true := by decide +kernel
theorem r6 : allFrom row 8 1536 = true := by decide +kernel
theorem r7 : allFrom row 8 1792 = true := by decide +kernel
theorem r8 : allFrom row 8 2048 = true := by decide +kernel
theorem r9 : allFrom row 8 2304 = true := by decide +kernel
theorem r10 : allFrom row 8 2560 = true := by decide +kernel
theorem r11 : allFrom row 8 2816 = true := by decide +kernel
theorem r12 : allFrom row 8 3072 = true := by decide +kernel
theorem r13 : allFrom row 8 3328 = true := by decide +kernel
theorem r14 : allFrom row 8 3584 = true := by decide +kernel
theorem r15 : allFrom row 8 3840 = true := by decide +kernel
theorem r16 : allFrom row 8 4096 = true := by decide +kernel
theorem r17 : allFrom row 8 4352 = true := by decide +kernel
theorem r18 : allFrom row 8 4608 = true := by decide +kernel
theorem r19 : allFrom row 8 4864 = true := by decide +kernel
theorem r20 : allFrom row 8 5120 = true := by decide +kernel
theorem r21 : allFrom row 8 5376 = true := by decide +kernel
theorem r22 : allFrom row 8 5632 = true := by decide +kernel
theorem r23 : allFrom row 8 5888 = true := by decide +kernel
theorem r24 : allFrom row 8 6144 = true := by decide +kernel
theorem r25 : allFrom row 8 6400 = true := by decide +kernel
theorem r26 : allFrom row 8 6656 = true := by decide +kernel
theorem r27 : allFrom row 8 6912 = true := by decide +kernel
theorem r28 : allFrom row 8 7168 = true := by decide +kernel
theorem r29 : allFrom row 8 7424 = true := by decide +kernel
theorem r30 : allFrom row 8 7680 = true := by decide +kernel
theorem r31 : allFrom row 8 7936 = true := by decide +kernel
theorem r32 : allFrom row 8 8192 = true := by decide +kernel
theorem r33 : allFrom row 8 8448 = true := by decide +kernel
theorem r34 : allFrom row 8 8704 = true := by decide +kernel
theorem r35 : allFrom row 8 8960 = true := by decide +kernel
theorem r36 : allFrom row 8 9216 = true := by decide +kernel
theorem r37 : allFrom row 8 9472 = true := by decide +kernel
theorem r38 : allFrom row 8 9728 = true := by decide +kernel
theorem r39 : allFrom row 8 9984 = true := by decide +kernel
theorem r40 : allFrom row 8 10240 = true := by decide +kernel
theorem r41 : allFrom row 8 10496 = true := by decide +kernel
theorem r42 : allFrom row 8 10752 = true := by decide +kernel
theorem r43 : allFrom row 8 11008 = true := by decide +kernel
theorem r44 : allFrom row 8 11264 = true := by decide +kernel

theorem rows : ∀ j < 45, allFrom row 8 (256 * j) = true := by
  intro j hj
  interval_cases j
  exacts [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44]

theorem row_ok {i : ℕ} (hi : i < 11520) : row i = true :=
  allFrom_spec (rows (i / 256) (by omega)) i (by omega) (by omega)

theorem row_spec {i : ℕ} (hi : i < 11520) :
    (∀ m, T i m < 11520 ∧ V (T i m) = step m (V i)) ∧ D i ≤ 9 ∧
    (D i = 0 → V i = edges.map idx) ∧ (D i = 0 ∨ ∃ m, D (T i m) < D i) := by
  have h := row_ok hi
  have hn : Nat.ble 11520 i = false := by
    rw [Bool.eq_false_iff]; intro h'; exact absurd (Nat.le_of_ble_eq_true h') (by omega)
  simp only [row, hn, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, beq_iff_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun h0 => ?_, ?_⟩
  · simpa [h0] using h3
  · by_cases h0 : D i = 0
    · exact Or.inl h0
    · right
      have : Nat.beq (D i) 0 = false := by rw [Bool.eq_false_iff]; exact fun h' => h0 (Nat.eq_of_beq_eq_true h')
      simpa [this] using h3

theorem range_mv : tetra.anyTurn = Set.range mv := by
  ext x; constructor
  · rintro ⟨f, j, hj, rfl⟩
    fin_cases f <;> fin_cases j <;> try exact absurd rfl hj
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
  · rintro ⟨m, rfl⟩
    exact ⟨_, _, by fin_cases m <;> decide, rfl⟩

def table : Table tetra.anyTurn (tetra.solved {.edge}) code 8 11520 where
  mv := mv
  step := step
  V := V
  T := T
  D := D
  range_mv := range_mv
  inv_mem := by
    rintro _ ⟨f, j, hj, rfl⟩
    exact ⟨f, -j, by simpa using hj, Equiv.ext fun _ => rfl⟩
  code_mul m g := by simp [code, step, idx_mv, Function.comp_def]
  pos := by norm_num
  start := by decide +kernel
  closed i hi m := (row_spec hi).1 m
  goal_of_zero i hi h0 g hg := by
    rw [(row_spec hi).2.2.1 h0, code, List.map_inj_left] at hg
    rintro ⟨κ, a, b⟩ hs
    obtain rfl : κ = .edge := hs
    exact idx_inj _ _ (hg _ (by simp [edges]))
  descend i hi := (row_spec hi).2.2.2

/-- God's number for the Pyraminx edges is at most 9. -/
theorem pyraminx_edges_le_9 : GodLE (tetra.solved {.edge}) tetra.anyTurn 9 :=
  table.godLE fun _ hi => (row_spec hi).2.1

end OpenCube.PyraminxEdges
