import Mathlib

/-- The cell (row, column) lies in the n × n grid. -/
def InGrid (n : ℕ) (c : ℕ × ℕ) : Prop := c.1 < n ∧ c.2 < n

/-- Two cells share a side. -/
def Side (c d : ℕ × ℕ) : Prop :=
  (c.1 = d.1 ∧ (c.2 + 1 = d.2 ∨ d.2 + 1 = c.2)) ∨ (c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1))

/-- A snake: the list s_1, …, s_k of its cells, from the head. -/
def IsSnake (n : ℕ) (s : List (ℕ × ℕ)) : Prop :=
  (∀ c ∈ s, InGrid n c) ∧ s.Nodup ∧ s.IsChain Side

/-- One move: a new free cell next to the head, and the last cell is left. -/
def Move (n : ℕ) (s s' : List (ℕ × ℕ)) : Prop :=
  ∃ c h t, s = h :: t ∧ InGrid n c ∧ c ∉ s ∧ Side c h ∧ s' = c :: s.dropLast

/-! ### A walk of the head gives a turn -/

lemma Side.symm {c d : ℕ × ℕ} (h : Side c d) : Side d c := by unfold Side at *; omega

/-- If the head walks along W, and a cell is entered again only after more than k steps, then the
body (the last k cells) moves from the start of W to its end. -/
lemma walk_moves (n k : ℕ) (hk : 0 < k) (W : List (ℕ × ℕ)) (hg : ∀ c ∈ W, InGrid n c)
    (hc : W.IsChain Side)
    (hfar : ∀ i j (hi : i < W.length) (hj : j < W.length), i < j → j ≤ i + k → W[i] ≠ W[j]) :
    ∀ t, t + k ≤ W.length → Relation.ReflTransGen (Move n) (W.take k).reverse
      ((W.drop t).take k).reverse := by
  intro t
  induction t with
  | zero => intro _; rw [List.drop_zero]
  | succ t ih =>
    intro ht
    refine (ih (by omega)).tail ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 : (W.drop t).take (m + 1) = W[t] :: (W.drop (t + 1)).take m := by
      rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
    have h2 : (W.drop (t + 1)).take (m + 1) = (W.drop (t + 1)).take m ++ [W[t + (m + 1)]] := by
      rw [List.take_succ_eq_append_getElem (by rw [List.length_drop]; omega), List.getElem_drop]
      congr 3; omega
    have h3 : (W.drop t).take (m + 1) = (W.drop t).take m ++ [W[t + m]] := by
      rw [List.take_succ_eq_append_getElem (by rw [List.length_drop]; omega), List.getElem_drop]
    refine ⟨W[t + (m + 1)], W[t + m], ((W.drop t).take m).reverse, ?_, hg _ (List.getElem_mem _), ?_, ?_, ?_⟩
    · rw [h3, List.reverse_append]; rfl
    · rw [List.mem_reverse, List.mem_iff_getElem]
      rintro ⟨i, hi, e⟩
      rw [List.length_take, List.length_drop] at hi
      rw [List.getElem_take, List.getElem_drop] at e
      exact hfar _ _ (by omega) (by omega) (by omega) (by omega) e
    · exact (List.isChain_iff_getElem.mp hc (t + m) (by omega)).symm
    · rw [h2, h1, List.reverse_append, List.reverse_cons (a := W[t]), List.dropLast_concat]; rfl

/-! ### The walk: streets, links and lanes on the 419 × 419 board -/

/-- Number of cells of a piece. Kinds: 0 street, 1 link, 2 and 3 right lane, 4 and 5 left lane. -/
def len (a : ℕ) : ℕ :=
  if a = 0 then 8340 else if a = 1 then 417 else if a = 2 then 1 else if a = 3 then 20
  else if a = 4 then 1 else 20

/-- Cell number p of piece number i of kind a. -/
def cell (a i p : ℕ) : ℕ × ℕ :=
  if a = 0 then (21 * i + (if p / 20 % 2 = 0 then p % 20 else 19 - p % 20), p / 20 + 1)
  else if a = 1 then (21 * i + 20, 417 - p)
  else if a = 2 then (21 * i + 19, 418)
  else if a = 3 then (21 * i + 20 + p, 418)
  else if a = 4 then (21 * i, 0)
  else (21 * i + 20 - p, 0)

/-- A piece with a direction (`true` forward) and the time when the head enters it. -/
structure Tok where
  a : ℕ
  i : ℕ
  d : Bool
  s : ℕ

def Tok.ok (t : Tok) : Bool :=
  Nat.blt t.a 6 && (if t.a % 2 = 0 then Nat.blt t.i 20 else Nat.blt t.i 19)

def Tok.at (t : Tok) (p : ℕ) : ℕ × ℕ := cell t.a t.i (if t.d then p else len t.a - 1 - p)

def Tok.cells (t : Tok) : List (ℕ × ℕ) := (List.range (len t.a)).map t.at

lemma len_pos (a : ℕ) : 0 < len a := by unfold len; split_ifs <;> omega

lemma ok_iff (t : Tok) : t.ok = true ↔ t.a < 6 ∧ (t.a % 2 = 0 → t.i < 20) ∧ (t.a % 2 ≠ 0 → t.i < 19) := by
  unfold Tok.ok
  rw [Bool.and_eq_true, Nat.blt_eq]
  split_ifs with h
  · rw [Nat.blt_eq]; exact ⟨fun h1 => ⟨h1.1, fun _ => h1.2, fun h2 => absurd h h2⟩, fun h1 => ⟨h1.1, h1.2.1 h⟩⟩
  · rw [Nat.blt_eq]; exact ⟨fun h1 => ⟨h1.1, fun h2 => absurd h2 h, fun _ => h1.2⟩, fun h1 => ⟨h1.1, h1.2.2 h⟩⟩

lemma cell_grid {a i p : ℕ} (h : a < 6 ∧ (a % 2 = 0 → i < 20) ∧ (a % 2 ≠ 0 → i < 19))
    (hp : p < len a) : InGrid 419 (cell a i p) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold InGrid cell
  unfold len at hp
  interval_cases a <;> simp at h2 h3 hp ⊢ <;> (try split_ifs) <;> omega

lemma cell_side {a i p : ℕ} (h : a < 6) (hp : p + 1 < len a) : Side (cell a i p) (cell a i (p + 1)) := by
  unfold Side cell
  unfold len at hp
  interval_cases a <;> simp at hp ⊢ <;> (try split_ifs) <;> omega

lemma cell_inj {a i p b j q : ℕ} (h : a < 6 ∧ (a % 2 = 0 → i < 20) ∧ (a % 2 ≠ 0 → i < 19))
    (h' : b < 6 ∧ (b % 2 = 0 → j < 20) ∧ (b % 2 ≠ 0 → j < 19)) (hp : p < len a) (hq : q < len b)
    (e : cell a i p = cell b j q) : a = b ∧ i = j ∧ p = q := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5, h6⟩ := h'
  unfold cell at e
  unfold len at hp hq
  interval_cases a <;> interval_cases b <;> simp at h2 h3 h5 h6 hp hq e ⊢ <;>
    (try split_ifs at e) <;> omega

/-- The block level check for two pieces, x before y: a cell of both is entered again only after
more than k steps. -/
def far (k : ℕ) (x y : Tok) : Bool :=
  !(Nat.beq x.a y.a) || (!(Nat.beq x.i y.i) ||
    (if x.d == y.d then Nat.blt (x.s + k) y.s else Nat.blt (x.s + k + len x.a) y.s))

def farAll (k : ℕ) : List Tok → Bool
  | [] => true
  | x :: l => l.all (far k x) && farAll k l

/-- The pieces follow each other: times add up and the cells at the joints share a side. -/
def joint (x y : Tok) : Bool :=
  Nat.beq y.s (x.s + len x.a) &&
  (let c := x.at (len x.a - 1); let e := y.at 0
   (Nat.beq c.1 e.1 && (Nat.beq (c.2 + 1) e.2 || Nat.beq (e.2 + 1) c.2)) ||
   (Nat.beq c.2 e.2 && (Nat.beq (c.1 + 1) e.1 || Nat.beq (e.1 + 1) c.1)))

def joints : List Tok → Bool
  | x :: y :: l => joint x y && joints (y :: l)
  | _ => true

def walk (l : List Tok) : List (ℕ × ℕ) := (l.map Tok.cells).flatten

/-- Walk together with the times. -/
def timed (l : List Tok) : List (ℕ × ℕ × ℕ) :=
  (l.map fun t => (List.range (len t.a)).map fun p => (t.s + p, t.at p)).flatten

lemma timed_snd (l : List Tok) : (timed l).map Prod.snd = walk l := by
  unfold timed walk
  rw [List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp, List.map_map, Tok.cells]
  rfl

lemma joint_iff {x y : Tok} (h : joint x y = true) :
    y.s = x.s + len x.a ∧ Side (x.at (len x.a - 1)) (y.at 0) := by
  unfold joint at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  exact ⟨h.1, h.2⟩

lemma timed_fst : ∀ (l : List Tok) (s : ℕ), joints l = true → (∀ x ∈ l.head?, x.s = s) →
    (timed l).map Prod.fst = List.range' s (timed l).length
  | [], _, _, _ => rfl
  | [x], s, _, h => by
    have h := h x rfl
    simp only [timed, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.map_map, List.length_map, List.length_range, List.range'_eq_map_range, h]
    rfl
  | x :: y :: l, s, hj, h => by
    have h := h x rfl
    simp only [joints, Bool.and_eq_true] at hj
    have h1 := (joint_iff hj.1).1
    have ih := timed_fst (y :: l) (s + len x.a) hj.2 (by
      intro z hz
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
      rw [← hz, h1, h])
    have e : timed (x :: y :: l) = ((List.range (len x.a)).map fun p => (x.s + p, x.at p)) ++ timed (y :: l) := rfl
    rw [e, List.map_append, ih, List.length_append, List.length_map, List.length_range,
      List.map_map, ← List.range'_append_1, List.range'_eq_map_range (n := len x.a), h]
    rfl

lemma timed_pairwise (k : ℕ) : ∀ l : List Tok, (∀ x ∈ l, x.ok = true) → farAll k l = true →
    (timed l).Pairwise fun u v => u.1 + k < v.1 ∨ u.2 ≠ v.2
  | [], _, _ => List.Pairwise.nil
  | x :: l, hok, hf => by
    simp only [farAll, Bool.and_eq_true, List.all_eq_true] at hf
    have ih := timed_pairwise k l (fun y hy => hok y (List.mem_cons_of_mem _ hy)) hf.2
    have hx := (ok_iff x).mp (hok x List.mem_cons_self)
    have e : timed (x :: l) = ((List.range (len x.a)).map fun p => (x.s + p, x.at p)) ++ timed l := rfl
    have hlt : ∀ (t : Tok) p, p < len t.a → (if t.d then p else len t.a - 1 - p) < len t.a := by
      intro t p hp; split_ifs <;> omega
    rw [e, List.pairwise_append]
    refine ⟨?_, ih, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro p q hp hq hpq
      right
      intro hc
      have hp := List.mem_range.mp hp
      have hq := List.mem_range.mp hq
      have := (cell_inj hx hx (hlt x p hp) (hlt x q hq) hc).2.2
      split_ifs at this <;> omega
    · intro u hu v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      have hp := List.mem_range.mp hp
      unfold timed at hv
      obtain ⟨L, hL, hv⟩ := List.mem_flatten.mp hv
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hL
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
      have hq := List.mem_range.mp hq
      by_cases hc : x.at p = y.at q
      · left
        have hy' := (ok_iff y).mp (hok y (List.mem_cons_of_mem _ hy))
        obtain ⟨h1, h2, h3⟩ := cell_inj hx hy' (hlt x p hp) (hlt y q hq) hc
        have hf := hf.1 y hy
        unfold far at hf
        simp only [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at hf
        rcases hf with hf | hf | hf
        · exact absurd h1 hf
        · exact absurd h2 hf
        · rw [← h1] at h3 hq
          change x.s + p + k < y.s + q
          cases hxd : x.d <;> cases hyd : y.d <;> rw [hxd, hyd] at hf h3 <;>
            simp at hf h3 <;> omega
      · right; exact hc

lemma walk_chain : ∀ l : List Tok, (∀ x ∈ l, x.ok = true) → joints l = true → (walk l).IsChain Side := by
  intro l hok hj
  have hne : [] ∉ l.map Tok.cells := by
    intro h
    obtain ⟨x, -, hx⟩ := List.mem_map.mp h
    have := congrArg List.length hx
    simp only [Tok.cells, List.length_map, List.length_range, List.length_nil] at this
    exact absurd this (len_pos _).ne'
  unfold walk
  rw [List.isChain_flatten hne]
  constructor
  · intro L hL
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hL
    have hx := (ok_iff x).mp (hok x hx)
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [Tok.cells, List.length_map, List.length_range] at hi
    simp only [Tok.cells, List.getElem_map, List.getElem_range, Tok.at]
    cases x.d
    · simp only [Bool.false_eq_true, ite_false]
      have := cell_side (i := x.i) hx.1 (p := len x.a - 1 - (i + 1)) (by omega)
      rw [show len x.a - 1 - (i + 1) + 1 = len x.a - 1 - i by omega] at this
      exact this.symm
    · simp only [ite_true]
      exact cell_side hx.1 hi
  · rw [List.isChain_map]
    clear hne hok
    induction l with
    | nil => exact List.IsChain.nil
    | cons x l ih =>
      cases l with
      | nil => exact List.IsChain.singleton _
      | cons y l =>
        simp only [joints, Bool.and_eq_true] at hj
        refine List.IsChain.cons_cons ?_ (ih hj.2)
        have h1 := (joint_iff hj.1).2
        intro c hc e he
        have h2 : x.cells.getLast? = some (x.at (len x.a - 1)) := by
          have h3 : len x.a = (len x.a - 1) + 1 := by have := len_pos x.a; omega
          unfold Tok.cells
          rw [h3, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat,
            Nat.add_sub_cancel]
        have h3 : y.cells.head? = some (y.at 0) := by
          have h3 : len y.a = (len y.a - 1) + 1 := by have := len_pos y.a; omega
          unfold Tok.cells
          rw [h3, List.range_succ_eq_map, List.map_cons, List.head?_cons]
        rw [h2] at hc
        rw [h3] at he
        rw [Option.mem_def, Option.some.injEq] at hc he
        rw [← hc, ← he]; exact h1

/-! ### The laps -/

def fwd : ℕ → List (ℕ × ℕ × Bool)
  | 0 => []
  | 1 => [(0, 0, true)]
  | m + 2 => fwd (m + 1) ++ [(1, m, true), (0, m + 1, true)]

/-- Streets j, j-1, …, j-m backward, with the links between them. -/
def back (j : ℕ) : ℕ → List (ℕ × ℕ × Bool)
  | 0 => [(0, j, false)]
  | m + 1 => back j m ++ [(1, j - m - 1, false), (0, j - m - 1, false)]

def right (j : ℕ) : ℕ → List (ℕ × ℕ × Bool)
  | 0 => [(2, j, true)]
  | m + 1 => right j m ++ [(3, j + m, true), (2, j + m + 1, true)]

def left : ℕ → List (ℕ × ℕ × Bool)
  | 0 => [(4, 0, true)]
  | m + 1 => [(4, m + 1, true), (5, m, true)] ++ left m

/-- Lap i for i = 1, …, 19. -/
def lap (i : ℕ) : List (ℕ × ℕ × Bool) :=
  fwd (20 - i) ++ right (19 - i) i ++ back 19 (i - 1) ++ (if i = 19 then [] else left (20 - i))

def pieces : List (ℕ × ℕ × Bool) :=
  ((List.range 19).map fun i => lap (i + 1)).flatten ++ [(1, 0, false), (0, 0, false)]

def withTimes : ℕ → List (ℕ × ℕ × Bool) → List Tok
  | _, [] => []
  | s, x :: l => ⟨x.1, x.2.1, x.2.2, s⟩ :: withTimes (s + len x.1) l

def toks : List Tok := withTimes 0 pieces

lemma toks_ok : toks.all Tok.ok = true := by decide +kernel
lemma toks_joints : joints toks = true := by decide +kernel
lemma toks_far : farAll 158460 toks = true := by decide +kernel

lemma toks_first : 158460 ≤ ((toks.take 37).map fun t => len t.a).sum := by decide +kernel
lemma toks_last : ((toks.drop (toks.length - 37)).map fun t => (t.a, t.i, t.d)) =
    ((toks.take 37).map fun t => (t.a, t.i, !t.d)).reverse := by decide +kernel
lemma toks_head : ∀ x ∈ toks.head?, x.s = 0 := by
  intro x hx
  have h : toks.head?.map Tok.s = some 0 := by decide +kernel
  rw [Option.mem_def.mp hx] at h
  exact Option.some.inj h

/-- The cells of a piece only depend on kind, number and direction. -/
def cellsOf (x : ℕ × ℕ × Bool) : List (ℕ × ℕ) :=
  (List.range (len x.1)).map fun p => cell x.1 x.2.1 (if x.2.2 then p else len x.1 - 1 - p)

lemma walk_eq (l : List Tok) : walk l = ((l.map fun t => (t.a, t.i, t.d)).map cellsOf).flatten := by
  rw [List.map_map]; rfl

lemma cellsOf_flip (a i : ℕ) (d : Bool) : cellsOf (a, i, !d) = (cellsOf (a, i, d)).reverse := by
  refine List.ext_getElem (by simp [cellsOf]) fun p h1 h2 => ?_
  simp only [cellsOf, List.length_map, List.length_range] at h1
  rw [List.getElem_reverse]
  simp only [cellsOf, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  congr 1
  cases d <;> simp <;> omega

lemma walk_flip (l l' : List Tok) (h : (l'.map fun t => (t.a, t.i, t.d)) =
    (l.map fun t => (t.a, t.i, !t.d)).reverse) : walk l' = (walk l).reverse := by
  rw [walk_eq, walk_eq, h, List.reverse_flatten, List.map_reverse, List.map_map, List.map_map,
    List.map_map]
  congr 2
  refine List.map_congr_left fun t _ => ?_
  exact cellsOf_flip _ _ _

lemma walk_append (l l' : List Tok) : walk (l ++ l') = walk l ++ walk l' := by
  unfold walk; rw [List.map_append, List.flatten_append]

lemma walk_length (l : List Tok) : (walk l).length = (l.map fun t => len t.a).sum := by
  unfold walk
  rw [List.length_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp, Tok.cells, List.length_map, List.length_range]

/-- A walk whose end is its beginning run backward turns the snake around. -/
lemma turn (n k : ℕ) (hk : 0 < k) (W P X Y : List (ℕ × ℕ)) (hg : ∀ c ∈ W, InGrid n c)
    (hc : W.IsChain Side)
    (hfar : ∀ i j (hi : i < W.length) (hj : j < W.length), i < j → j ≤ i + k → W[i] ≠ W[j])
    (hP : k ≤ P.length) (h1 : W = P ++ X) (h2 : W = Y ++ P.reverse) :
    ∃ s : List (ℕ × ℕ), s.length = k ∧ IsSnake n s ∧ Relation.ReflTransGen (Move n) s s.reverse := by
  have hl : P.length ≤ W.length := by rw [h1, List.length_append]; omega
  have hY : W.length = Y.length + P.length := by
    conv_lhs => rw [h2]
    rw [List.length_append, List.length_reverse]
  refine ⟨(W.take k).reverse, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [List.length_reverse, List.length_take]; omega
  · intro c h
    exact hg c (List.mem_of_mem_take (List.mem_reverse.mp h))
  · rw [List.nodup_reverse, List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_take] at hi hj
    rw [List.getElem_take, List.getElem_take]
    exact hfar i j (by omega) (by omega) hij (by omega)
  · rw [List.isChain_reverse]
    exact (hc.take k).imp fun _ _ h => h.symm
  · have h := walk_moves n k hk W hg hc hfar (W.length - k) (by omega)
    have e : (W.drop (W.length - k)).take k = (W.take k).reverse := by
      have e1 : W.drop (W.length - k) = (P.take k).reverse := by
        have : W.length - k = Y.length + (P.length - k) := by omega
        rw [this]
        conv_lhs => rw [h2]
        rw [← List.drop_drop, List.drop_left, List.drop_reverse, Nat.sub_sub_self hP]
      have e2 : W.take k = P.take k := by rw [h1, List.take_append_of_le_length hP]
      rw [e1, e2, List.take_of_length_le]
      rw [List.length_reverse, List.length_take]; omega
    rwa [e] at h

lemma snake (k : ℕ) (hk : k = 158460) :
    ∃ s : List (ℕ × ℕ), s.length = k ∧ IsSnake 419 s ∧ Relation.ReflTransGen (Move 419) s s.reverse := by
  have hok : ∀ x ∈ toks, x.ok = true := List.all_eq_true.mp toks_ok
  have hf : farAll k toks = true := by rw [hk]; exact toks_far
  have h1 := timed_pairwise k toks hok hf
  have h2 := timed_fst toks 0 toks_joints toks_head
  have h3 := timed_snd toks
  have hlen : (walk toks).length = (timed toks).length := by rw [← h3, List.length_map]
  refine turn 419 k (by omega) (walk toks) (walk (toks.take 37)) (walk (toks.drop 37))
    (walk (toks.take (toks.length - 37))) ?_ (walk_chain toks hok toks_joints) ?_ ?_ ?_ ?_
  · intro c hc
    unfold walk at hc
    obtain ⟨L, hL, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hL
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    have hp := List.mem_range.mp hp
    refine cell_grid ((ok_iff x).mp (hok x hx)) ?_
    split_ifs <;> omega
  · intro i j hi hj hij hjk
    rw [List.pairwise_iff_getElem] at h1
    have h4 := h1 i j (by omega) (by omega) hij
    have hfst : ∀ i (hi : i < (timed toks).length), ((timed toks)[i]).1 = i := by
      intro i hi
      have : ((timed toks).map Prod.fst)[i]'(by rwa [List.length_map]) = i := by
        simp only [h2, List.getElem_range', Nat.zero_add, Nat.one_mul]
      rwa [List.getElem_map] at this
    have hsnd : ∀ i (hi : i < (walk toks).length), (walk toks)[i] = ((timed toks)[i]'(by omega)).2 := by
      intro i hi
      simp only [← h3, List.getElem_map]
    rw [hfst, hfst] at h4
    rw [hsnd i hi, hsnd j hj]
    exact h4.resolve_left (by omega)
  · rw [walk_length, hk]; exact toks_first
  · rw [← walk_append, List.take_append_drop]
  · rw [← walk_flip _ _ toks_last, ← walk_append, List.take_append_drop]

/-- USA TST 2019 Problem 3. The answer is yes: there is an integer n > 1 (n = 419 works) and a snake of
length k ≥ 0.9 n² in the n × n grid that can turn around. A snake is a list of pairwise distinct cells
of the grid, neighbors in the list sharing a side; a move puts a new head on a free cell next to the
old head and leaves the last cell. Turning around means to reach the same list in the reversed order
after finitely many moves. -/
theorem tst2019_p3 : ∃ n > 1, ∃ s : List (ℕ × ℕ), IsSnake n s ∧
    (0.9 : ℝ) * (n : ℝ) ^ 2 ≤ s.length ∧ Relation.ReflTransGen (Move n) s s.reverse := by
  obtain ⟨s, h1, h2, h3⟩ := snake _ rfl
  exact ⟨419, by norm_num, s, h2, by rw [h1]; norm_num, h3⟩

#print axioms tst2019_p3
