/-
Counting lower bounds for God's number.

If at least `N` positions can be told apart and fewer than `N` turn sequences in normal form have
length at most `d`, some position needs more than `d` moves.

* `Big` builds many distinguishable positions from a base and transversals.
* `Automaton` bounds the number of normal forms.  Its state remembers which faces are pointless next:
  the face just turned, and every face that could have been turned earlier instead.
-/
import OpenCube.Basic

namespace OpenCube.Counting

/-! ### Many positions -/

section Big
variable {X : Type*} [DecidableEq X]
open Equiv

/-- `H` holds `n` elements that fix `pre` and send the list `bs` to different places. -/
def Big (H : Subgroup (Perm X)) (pre bs : List X) (n : ℕ) : Prop :=
  ∃ A : Finset (Perm X), (∀ g ∈ A, g ∈ H ∧ ∀ b ∈ pre, g b = b) ∧
    Set.InjOn (fun g : Perm X => bs.map g) A ∧ n ≤ A.card

theorem Big.nil (H : Subgroup (Perm X)) (pre : List X) : Big H pre [] 1 :=
  ⟨{1}, by simp [one_mem], by simp, by simp⟩

theorem Big.cons {H : Subgroup (Perm X)} {pre bs : List X} {b : X} {n : ℕ} (L : List (Perm X))
    (hL : ∀ u ∈ L, u ∈ H ∧ ∀ p ∈ pre, u p = p) (hb : (L.map fun u => u b).Nodup)
    (h : Big H (pre ++ [b]) bs n) : Big H pre (b :: bs) (L.length * n) := by
  classical
  obtain ⟨A, hA, hinj, hn⟩ := h
  have hLn : L.Nodup := List.Nodup.of_map _ hb
  have hfix : ∀ a ∈ A, a b = b := fun a ha => (hA a ha).2 b (by simp)
  have huniq : ∀ u ∈ L, ∀ v ∈ L, u b = v b → u = v := fun u hu v hv e =>
    List.inj_on_of_nodup_map hb hu hv e
  have key : ∀ u ∈ L, ∀ a ∈ A, ∀ v ∈ L, ∀ c ∈ A,
      (b :: bs).map (u * a : Perm X) = (b :: bs).map (v * c : Perm X) → u = v ∧ a = c := by
    intro u hu a ha v hv c hc e
    simp only [List.map_cons, Perm.mul_apply, List.cons.injEq, hfix a ha, hfix c hc] at e
    obtain rfl := huniq u hu v hv e.1
    refine ⟨rfl, hinj ha hc ?_⟩
    have := e.2
    rw [List.map_inj_left] at this
    exact List.map_inj_left.mpr fun x hx => u.injective (this x hx)
  refine ⟨(L.toFinset ×ˢ A).image fun p => p.1 * p.2, ?_, ?_, ?_⟩
  · intro g hg
    simp only [Finset.mem_image, Finset.mem_product, List.mem_toFinset, Prod.exists] at hg
    obtain ⟨u, a, ⟨hu, ha⟩, rfl⟩ := hg
    refine ⟨mul_mem (hL u hu).1 (hA a ha).1, fun p hp => ?_⟩
    rw [Perm.mul_apply, (hA a ha).2 p (by simp [hp]), (hL u hu).2 p hp]
  · intro g hg g' hg' e
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      List.mem_toFinset, Prod.exists] at hg hg'
    obtain ⟨u, a, ⟨hu, ha⟩, rfl⟩ := hg
    obtain ⟨v, c, ⟨hv, hc⟩, rfl⟩ := hg'
    obtain ⟨rfl, rfl⟩ := key u hu a ha v hv c hc e
    rfl
  · rw [Finset.card_image_of_injOn, Finset.card_product, List.toFinset_card_of_nodup hLn]
    · exact Nat.mul_le_mul_left _ hn
    · rintro ⟨u, a⟩ h₁ ⟨v, c⟩ h₂ e
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, List.mem_toFinset] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := key u h₁.1 a h₁.2 v h₂.1 c h₂.2 (by
        have e' : u * a = v * c := e
        rw [e'])
      rfl

end Big

/-! ### Few normal forms -/

section Words
variable {F k : ℕ} [NeZero k] {G : Type*} [Group G]

/-- A move: which face, and how far. -/
abbrev Move (F k : ℕ) := Fin F × Fin k

/-- The turns `t f j` of face `f` add up, and commute when `comm` says so. -/
structure Turns (t : Fin F → Fin k → G) (comm : Fin F → Fin F → Bool) : Prop where
  zero : ∀ f, t f 0 = 1
  add : ∀ f i j, t f i * t f j = t f (i + j)
  comm : ∀ f g, comm f g = true → ∀ i j, t f i * t g j = t g j * t f i

/-- Finitely many states; `forb s f`: turning `f` next is pointless. -/
structure Automaton (F q : ℕ) (comm : Fin F → Fin F → Bool) where
  start : Fin q
  forb : Fin q → Fin F → Bool
  next : Fin q → Fin F → Fin q
  start_ok : ∀ f, forb start f = false
  next_ok : ∀ s f, forb s f = false → ∀ g, forb (next s f) g = true →
    g = f ∨ comm f g = true ∧ (g < f ∨ forb s g = true)

/-- Words are read as numbers in base `F + 1`, so shorter words are smaller. -/
def val (w : List (Move F k)) : ℕ := w.foldl (fun v m => (F + 1) * v + (m.1.val + 1)) 0

theorem val_snoc (w : List (Move F k)) (m : Move F k) :
    val (w ++ [m]) = (F + 1) * val w + (m.1.val + 1) := by simp [val]

theorem val_append (p w : List (Move F k)) : val (p ++ w) = val p * (F + 1) ^ w.length + val w := by
  induction w using List.reverseRecOn with
  | nil => simp [val]
  | append_singleton w m ih =>
    rw [← List.append_assoc, val_snoc, ih, val_snoc]
    simp only [List.length_append, List.length_singleton, pow_succ]
    ring

variable {t : Fin F → Fin k → G} {comm : Fin F → Fin F → Bool} {q : ℕ}

def eval (t : Fin F → Fin k → G) (w : List (Move F k)) : G := (w.map fun m => t m.1 m.2).prod

theorem eval_append (p w : List (Move F k)) : eval t (p ++ w) = eval t p * eval t w := by
  simp [eval]

/-- After `p`, a turn of `g` can be absorbed into something smaller. -/
def Absorbs (t : Fin F → Fin k → G) (p : List (Move F k)) (g : Fin F) : Prop :=
  ∀ j, ∃ p' : List (Move F k), eval t p' = eval t p * t g j ∧ p'.length ≤ p.length + 1 ∧
    val p' ≤ (F + 1) * val p

theorem Absorbs.same (ht : Turns t comm) (p : List (Move F k)) (f : Fin F) (i : Fin k) :
    Absorbs t (p ++ [(f, i)]) f := fun j => by
  refine ⟨p ++ [(f, i + j)], ?_, by simp, ?_⟩
  · simp [eval, mul_assoc, ht.add]
  · rw [val_snoc, val_snoc]; exact Nat.le_mul_of_pos_left _ (by omega)

theorem Absorbs.lower (ht : Turns t comm) (p : List (Move F k)) {f g : Fin F} (i : Fin k)
    (hc : comm f g = true) (hlt : g < f) : Absorbs t (p ++ [(f, i)]) g := fun j => by
  refine ⟨p ++ [(g, j)] ++ [(f, i)], ?_, by simp, ?_⟩
  · simp [eval, mul_assoc, ht.comm f g hc i j]
  · rw [val_snoc, val_snoc, val_snoc]
    have h₁ : g.val + 1 ≤ f.val := hlt
    have h₂ := f.isLt
    nlinarith [Nat.mul_le_mul_left (F + 1) h₁]

theorem Absorbs.keep (ht : Turns t comm) {p : List (Move F k)} {f g : Fin F} (i : Fin k)
    (hc : comm f g = true) (h : Absorbs t p g) : Absorbs t (p ++ [(f, i)]) g := fun j => by
  obtain ⟨p', he, hl, hv⟩ := h j
  refine ⟨p' ++ [(f, i)], ?_, by simpa using hl, ?_⟩
  · rw [eval_append, he, eval_append, mul_assoc, mul_assoc]
    congr 1
    simpa [eval] using (ht.comm f g hc i j).symm
  · rw [val_snoc, val_snoc]
    nlinarith [Nat.mul_le_mul_left (F + 1) hv]

/-- Words the automaton accepts from state `s`; every turn is a real one. -/
def Normal (M : Automaton F q comm) : Fin q → List (Move F k) → Prop
  | _, [] => True
  | s, m :: w => M.forb s m.1 = false ∧ m.2 ≠ 0 ∧ Normal M (M.next s m.1) w

theorem normal_of_minimal (ht : Turns t comm) (M : Automaton F q comm) :
    ∀ (w p : List (Move F k)) (s : Fin q), (∀ g, M.forb s g = true → Absorbs t p g) →
      (∀ m ∈ w, m.2 ≠ 0) →
      (∀ v, eval t v = eval t (p ++ w) → v.length ≤ (p ++ w).length → val (p ++ w) ≤ val v) →
      Normal M s w
  | [], _, _, _, _, _ => trivial
  | (f, i) :: w, p, s, hs, hw, hmin => by
    have hf : M.forb s f = false := by
      by_contra hne
      obtain ⟨p', he, hl, hv⟩ := hs f (by simpa using hne) i
      have hcons : p ++ (f, i) :: w = p ++ [(f, i)] ++ w := by simp
      have := hmin (p' ++ w)
        (by rw [hcons, eval_append, eval_append, eval_append, he]; simp [eval]) (by simp; omega)
      rw [hcons, val_append (p ++ [(f, i)]), val_append p', val_snoc] at this
      have hpos : 0 < (F + 1) ^ w.length := by positivity
      nlinarith [Nat.mul_le_mul_right ((F + 1) ^ w.length) hv]
    refine ⟨hf, hw _ (by simp), normal_of_minimal ht M w (p ++ [(f, i)]) _ ?_
      (fun m hm => hw m (by simp [hm])) (by simpa using hmin)⟩
    intro g hg
    rcases M.next_ok s f hf g hg with rfl | ⟨hc, hlt | hold⟩
    · exact Absorbs.same ht p g i
    · exact Absorbs.lower ht p i hc hlt
    · exact Absorbs.keep ht i hc (hs g hold)

/-- Every product of at most `d` turns is the value of a normal form of length at most `d`. -/
theorem exists_normal (ht : Turns t comm) (M : Automaton F q comm) {d : ℕ} {x : G}
    (hx : Within {m | ∃ f j, j ≠ 0 ∧ m = t f j} d x) :
    ∃ w : List (Move F k), Normal M M.start w ∧ w.length ≤ d ∧ eval t w = x := by
  classical
  have hex : ∃ n, ∃ w : List (Move F k), (∀ m ∈ w, m.2 ≠ 0) ∧ w.length ≤ d ∧ eval t w = x ∧
      val w = n := by
    obtain ⟨l, hl, hd, rfl⟩ := hx
    have : ∀ l : List G, (∀ m ∈ l, m ∈ {m | ∃ f j, j ≠ 0 ∧ m = t f j}) →
        ∃ w : List (Move F k), (∀ m ∈ w, m.2 ≠ 0) ∧ w.length = l.length ∧ eval t w = l.prod := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨[], by simp, rfl, rfl⟩
      | cons a l ih =>
        intro h
        obtain ⟨f, j, hj, rfl⟩ := h a (by simp)
        obtain ⟨w, hw, hlen, he⟩ := ih fun m hm => h m (by simp [hm])
        refine ⟨(f, j) :: w, ?_, by simp [hlen], by simp [← he, eval]⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        exacts [hj, hw m hm]
    obtain ⟨w, hw, hlen, he⟩ := this l hl
    exact ⟨_, w, hw, by omega, he, rfl⟩
  obtain ⟨w, hw, hd, he, hv⟩ := Nat.find_spec hex
  refine ⟨w, normal_of_minimal ht M w [] M.start (by simp [M.start_ok]) hw ?_, hd, he⟩
  intro v hev hlen
  simp only [List.nil_append] at hev hlen ⊢
  -- drop trivial turns: the value only goes down
  have drop : ∀ v : List (Move F k), ∃ u : List (Move F k), (∀ m ∈ u, m.2 ≠ 0) ∧
      u.length ≤ v.length ∧ eval t u = eval t v ∧ val u ≤ val v := by
    intro v
    induction v using List.reverseRecOn with
    | nil => exact ⟨[], by simp, le_rfl, rfl, le_rfl⟩
    | append_singleton v m ih =>
      obtain ⟨u, hu, hl, he, hval⟩ := ih
      by_cases h0 : m.2 = 0
      · refine ⟨u, hu, by simp; omega, ?_, ?_⟩
        · rw [eval_append, he]; simp [eval, h0, ht.zero]
        · rw [val_snoc]; nlinarith
      · refine ⟨u ++ [m], ?_, by simpa using hl, by rw [eval_append, eval_append, he], ?_⟩
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hu a ha
          · obtain rfl := List.mem_singleton.mp ha; exact h0
        · rw [val_snoc, val_snoc]; have := Nat.mul_le_mul_left (F + 1) hval; omega
  obtain ⟨u, hu, hul, hue, huv⟩ := drop v
  rw [hv]
  exact (Nat.find_min' hex ⟨u, hu, by omega, by rw [hue, hev, he], rfl⟩).trans huv

/-- `c n s` bounds the number of normal forms of length at most `n` from state `s`. -/
theorem card_normal_le (M : Automaton F q comm) (c : ℕ → Fin q → ℕ) (h0 : ∀ s, 1 ≤ c 0 s)
    (hs : ∀ n s, 1 + ∑ f, (if M.forb s f then 0 else (k - 1) * c n (M.next s f)) ≤ c (n + 1) s) :
    ∀ n s, ∃ W : Finset (List (Move F k)), W.card ≤ c n s ∧
      ∀ w, Normal M s w → w.length ≤ n → w ∈ W := by
  classical
  intro n
  induction n with
  | zero =>
    exact fun s => ⟨{[]}, by simpa using h0 s, fun w _ hl => by
      simpa using List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)⟩
  | succ n ih =>
    intro s
    choose W hW hmem using ih
    let U : Fin F → Finset (List (Move F k)) := fun f => if M.forb s f then ∅ else
      ((Finset.univ.erase (0 : Fin k)) ×ˢ W (M.next s f)).image fun p => (f, p.1) :: p.2
    refine ⟨insert [] (Finset.univ.biUnion U), ?_, ?_⟩
    · refine (Finset.card_insert_le _ _).trans ?_
      rw [Nat.add_comm]
      refine le_trans (Nat.add_le_add_left ?_ 1) (hs n s)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun f _ => ?_)
      by_cases hf : M.forb s f = true
      · simp [U, hf]
      · simp only [U, hf, Bool.false_eq_true, ite_false]
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (hW _)
    · rintro (_ | ⟨⟨f, i⟩, w⟩) hw hl
      · simp
      · obtain ⟨hf, hi, hw⟩ := hw
        have := hmem _ w hw (by simpa using hl)
        simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_biUnion, Finset.mem_univ, true_and,
          false_or]
        exact ⟨f, by simpa [U, hf] using ⟨hi, this⟩⟩

end Words

/-! ### The bound -/

/-- More distinguishable positions than normal forms: some position needs more than `d` moves.
`goal` must leave every sticker of `bs` in place. -/
theorem not_godLE {F k q : ℕ} [NeZero k] {X : Type*} [DecidableEq X]
    {t : Fin F → Fin k → Equiv.Perm X} {comm : Fin F → Fin F → Bool} (ht : Turns t comm)
    (M : Automaton F q comm) {S goal : Set (Equiv.Perm X)} (hS : S = {m | ∃ f j, j ≠ 0 ∧ m = t f j})
    {bs : List X} (hgoal : ∀ g ∈ goal, ∀ b ∈ bs, g b = b) {N d : ℕ}
    (hbig : Big (Subgroup.closure S) [] bs N) (W : Finset (List (Move F k)))
    (hW : ∀ w, Normal M M.start w → w.length ≤ d → w ∈ W) (hlt : W.card < N) :
    ¬ GodLE goal S d := by
  classical
  intro H
  obtain ⟨A, hA, hinj, hn⟩ := hbig
  have : ∀ g ∈ A, ∃ w ∈ W, ∀ b ∈ bs, eval t w (g b) = b := fun g hg => by
    obtain ⟨x, hx, hxg⟩ := H g (hA g hg).1
    rw [hS] at hx
    obtain ⟨w, hw, hl, rfl⟩ := exists_normal ht M hx
    exact ⟨w, hW w hw hl, hgoal _ hxg⟩
  choose! φ hφ hfix using this
  refine absurd (Finset.card_le_card_of_injOn φ hφ fun g hg g' hg' e => ?_) (by omega)
  refine hinj hg hg' (List.map_inj_left.mpr fun b hb => (eval t (φ g)).injective ?_)
  rw [hfix g hg b hb, e, hfix g' hg' b hb]

end OpenCube.Counting
