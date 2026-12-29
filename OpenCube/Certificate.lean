/-
God's number from an exhaustive table, checked by the kernel (no `native_decide`).

The table lists every position, what each move does to it, and a distance.  The checks are local
(one row at a time), so the certificate can be produced by any untrusted program.
-/
import OpenCube.Solids

namespace OpenCube

section Table
variable {G α : Type*} [Group G] {S goal : Set G} {r n d : ℕ}

/-- `V i` is the code of position `i`, `T i m` the position after move `m`, `D i` its distance. -/
structure Table (S goal : Set G) (code : G → α) (r n : ℕ) where
  mv : Fin r → G
  step : Fin r → α → α
  V : ℕ → α
  T : ℕ → Fin r → ℕ
  D : ℕ → ℕ
  range_mv : S = Set.range mv
  inv_mem : ∀ m ∈ S, m⁻¹ ∈ S
  code_mul : ∀ m g, code (mv m * g) = step m (code g)
  pos : 0 < n
  start : V 0 = code 1
  closed : ∀ i < n, ∀ m, T i m < n ∧ V (T i m) = step m (V i)
  goal_of_zero : ∀ i < n, D i = 0 → ∀ g, code g = V i → g ∈ goal
  descend : ∀ i < n, D i = 0 ∨ ∃ m, D (T i m) < D i

variable {code : G → α}

theorem Table.reach (t : Table S goal code r n) {g : G} (hg : g ∈ Subgroup.closure S) :
    ∃ i < n, code g = t.V i := by
  have key : ∀ m ∈ S, ∀ g, (∃ i < n, code g = t.V i) → ∃ i < n, code (m * g) = t.V i := by
    rintro m hm g ⟨i, hi, h⟩
    rw [t.range_mv] at hm
    obtain ⟨a, rfl⟩ := hm
    exact ⟨t.T i a, (t.closed i hi a).1, by rw [t.code_mul, h, (t.closed i hi a).2]⟩
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0, t.pos, t.start.symm⟩
  | mul_left x hx y _ ih => exact key x hx y ih
  | inv_mul_cancel x hx y _ ih => exact key _ (t.inv_mem x hx) y ih

theorem Table.solve (t : Table S goal code r n) :
    ∀ e, ∀ i < n, t.D i ≤ e → ∀ g, code g = t.V i → ∃ x, Within S e x ∧ x * g ∈ goal := by
  intro e
  induction e with
  | zero => exact fun i hi h g hg =>
      ⟨1, ⟨[], by simp, by simp, rfl⟩, by simpa using t.goal_of_zero i hi (by omega) g hg⟩
  | succ e ih =>
    intro i hi h g hg
    rcases t.descend i hi with h0 | ⟨m, hm⟩
    · exact ⟨1, ⟨[], by simp, by simp, rfl⟩, by simpa using t.goal_of_zero i hi h0 g hg⟩
    · obtain ⟨x, hx, hxg⟩ := ih (t.T i m) (t.closed i hi m).1 (by omega) (t.mv m * g)
        (by rw [t.code_mul, hg, (t.closed i hi m).2])
      refine ⟨x * t.mv m, hx.mul ⟨[t.mv m], ?_, by simp, by simp⟩, by simpa [mul_assoc] using hxg⟩
      simp [t.range_mv]

theorem Table.godLE (t : Table S goal code r n) (h : ∀ i < n, t.D i ≤ d) : GodLE goal S d :=
  fun g hg => let ⟨i, hi, hgi⟩ := t.reach hg; t.solve d i hi (h i hi) g hgi

end Table

/-! ### Kernel-friendly tables

Rows are packed into natural numbers of a few hundred bytes, kept in a binary tree.  (One huge number
also works, but every lookup leaves a copy of it in the kernel's cache.) -/

/-- The `i`-th `w`-bit digit of `x`. -/
def digit (w x i : ℕ) : ℕ := (x >>> (w * i)) % 2 ^ w

/-- A lookup tree; the low bit of the index chooses the branch. -/
inductive Tree
  | leaf (x : ℕ)
  | node (even odd : Tree)

def Tree.get : Tree → ℕ → ℕ
  | .leaf x, _ => x
  | .node l r, i => bif Nat.beq (i % 2) 0 then l.get (i / 2) else r.get (i / 2)

/-- Entry `i` of a table of `w`-bit entries stored `c` to a leaf. -/
def Tree.entry (t : Tree) (w c i : ℕ) : ℕ := digit w (t.get (i / c)) (i % c)

/-- `p` holds on `[b, b + 2^k)`, by halving, so the recursion depth is only `k`. -/
def allFrom (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, b => p b
  | k + 1, b => allFrom p k b && allFrom p k (b + 2 ^ k)

theorem allFrom_spec {p : ℕ → Bool} : ∀ {k b}, allFrom p k b = true → ∀ i, b ≤ i → i < b + 2 ^ k → p i = true
  | 0, b, h, i, h₁, h₂ => by
    obtain rfl : i = b := by simp at h₂; omega
    exact h
  | k + 1, b, h, i, h₁, h₂ => by
    simp only [allFrom, Bool.and_eq_true] at h
    by_cases hi : i < b + 2 ^ k
    · exact allFrom_spec h.1 i h₁ hi
    · exact allFrom_spec h.2 i (by omega) (by rw [pow_succ] at h₂; omega)

end OpenCube
