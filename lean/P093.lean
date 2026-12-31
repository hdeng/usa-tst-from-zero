import Mathlib

open Finset
open scoped List

/-- `Wins c k C`: from the necklace C the player who removes `c, !c, c` moves first and the two
players, alternating, can remove all beads in exactly k turns.
(`true` is turquoise, `false` is sapphire, `Cycle` is a circular list.) -/
def Wins : Bool → ℕ → Cycle Bool → Prop
  | _, 0, C => C = Cycle.nil
  | c, k + 1, C => ∃ l : List Bool, C = ((c :: (!c) :: c :: l : List Bool) : Cycle Bool) ∧
      Wins (!c) k (l : Cycle Bool)

/-- Number of equal neighbors in a row. -/
def pr : List Bool → ℕ
  | a :: b :: l => (if a = b then 1 else 0) + pr (b :: l)
  | _ => 0

/-- Number of equal neighbors around the circle. -/
def cp : List Bool → ℕ
  | [] => 0
  | a :: l => pr (a :: l ++ [a])

/-- No three equal beads in a row on the circle. -/
def N3 (l : List Bool) : Prop := ∀ x r, ¬ l ~r x :: x :: x :: r

lemma pr_snoc : ∀ (l : List Bool) (a b : Bool), pr (l ++ [a, b]) = pr (l ++ [a]) + if a = b then 1 else 0
  | [], a, b => by simp [pr]
  | [x], a, b => by simp [pr]
  | x :: y :: l, a, b => by
    have := pr_snoc (y :: l) a b
    simp only [List.cons_append, pr] at this ⊢
    rw [this, add_assoc]

lemma cp_rot1 (a : Bool) (l : List Bool) : cp (l ++ [a]) = cp (a :: l) := by
  cases l with
  | nil => rfl
  | cons b l =>
    change pr (b :: (l ++ [a]) ++ [b]) = pr (a :: b :: l ++ [a])
    have h := pr_snoc (b :: l) a b
    simp only [List.cons_append, List.append_assoc, List.nil_append, pr] at h ⊢
    rw [h, add_comm]

lemma cp_rot {l l' : List Bool} (h : l ~r l') : cp l = cp l' := by
  obtain ⟨n, rfl⟩ := h
  induction n generalizing l with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    cases l with
    | nil => simp
    | cons a l => rw [List.rotate_cons_succ, ← ih, cp_rot1]

/-- The effect of a removal on the number of equal neighbors. -/
lemma cp_move (c : Bool) (l : List Bool) :
    cp (c :: (!c) :: c :: l) ≤ cp l + 1 ∧ (l ≠ [] → cp l ≤ cp (c :: (!c) :: c :: l) + 1) := by
  rcases l with _ | ⟨a, l⟩
  · cases c <;> simp [cp, pr]
  · rcases List.eq_nil_or_concat l with rfl | ⟨l, b, rfl⟩
    · cases c <;> cases a <;> simp [cp, pr]
    · have h1 := pr_snoc (a :: l) b c
      have h2 := pr_snoc (a :: l) b a
      simp only [cp, pr, List.cons_append, List.concat_eq_append, List.append_assoc,
        List.nil_append] at h1 h2 ⊢
      rw [h1, h2]
      cases a <;> cases b <;> cases c <;> simp <;> omega

lemma win_marks : ∀ (k : ℕ) (c : Bool) (l : List Bool), Wins c k (l : Cycle Bool) → cp l ≤ k := by
  intro k
  induction k with
  | zero =>
    intro c l h
    have h : (l : Cycle Bool) = Cycle.nil := h
    rw [Cycle.coe_eq_nil] at h
    rw [h]; exact le_rfl
  | succ k ih =>
    rintro c l ⟨r, h1, h2⟩
    have h3 := ih _ _ h2
    rw [Cycle.coe_eq_coe] at h1
    rw [cp_rot h1]
    have := (cp_move c r).1
    omega

/-! ### Reading the circle by positions -/

/-- Bead number i, counted around and around. -/
def bead (l : List Bool) (i : ℕ) : Bool := l.getD (i % l.length) false

lemma bead_per (l : List Bool) (i : ℕ) : bead l (i + l.length) = bead l i := by
  unfold bead; rw [Nat.add_mod_right]

lemma rot_get (l : List Bool) (i j : ℕ) (hj : j < l.length) :
    (l.rotate i).getD j false = bead l (i + j) := by
  have h : j < (l.rotate i).length := by rwa [List.length_rotate]
  have h2 : (i + j) % l.length < l.length := Nat.mod_lt _ (by omega)
  unfold bead
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h2, List.getElem_rotate]
  congr 2
  rw [add_comm]

lemma factor3 (l : List Bool) (i : ℕ) (h : 3 ≤ l.length) :
    ∃ r, l ~r bead l i :: bead l (i + 1) :: bead l (i + 2) :: r := by
  have h0 := rot_get l i 0 (by omega)
  have h1 := rot_get l i 1 (by omega)
  have h2 := rot_get l i 2 (by omega)
  have hl : 3 ≤ (l.rotate i).length := by rwa [List.length_rotate]
  have hr : l ~r l.rotate i := ⟨i, rfl⟩
  generalize l.rotate i = L at *
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp at hl
  · refine ⟨r, ?_⟩
    rw [← h1, ← h2, ← Nat.add_zero i, ← h0]; exact hr

lemma factor4 (l : List Bool) (i : ℕ) (h : 4 ≤ l.length) :
    ∃ r, l ~r bead l i :: bead l (i + 1) :: bead l (i + 2) :: bead l (i + 3) :: r := by
  have h0 := rot_get l i 0 (by omega)
  have h1 := rot_get l i 1 (by omega)
  have h2 := rot_get l i 2 (by omega)
  have h3 := rot_get l i 3 (by omega)
  have hl : 4 ≤ (l.rotate i).length := by rwa [List.length_rotate]
  have hr : l ~r l.rotate i := ⟨i, rfl⟩
  generalize l.rotate i = L at *
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp at hl
  · simp at hl
  · refine ⟨r, ?_⟩
    rw [← h1, ← h2, ← h3, ← Nat.add_zero i, ← h0]; exact hr

lemma count_sum (b : Bool) : ∀ L : List Bool,
    L.count b = ∑ i ∈ range L.length, if L.getD i false = b then 1 else 0
  | [] => rfl
  | a :: L => by
    rw [List.length_cons, sum_range_succ', List.count_cons, count_sum b L]
    simp only [List.getD_cons_succ, List.getD_cons_zero, beq_iff_eq]

lemma pr_sum : ∀ (a : Bool) (L : List Bool),
    pr (a :: L) = ∑ i ∈ range L.length, if (a :: L).getD i false = (a :: L).getD (i + 1) false then 1 else 0
  | _, [] => rfl
  | a, b :: L => by
    rw [List.length_cons, sum_range_succ', pr, pr_sum b L, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]

lemma count_bead (l : List Bool) (b : Bool) :
    l.count b = ∑ i ∈ range l.length, if bead l i = b then 1 else 0 := by
  rw [count_sum]
  refine sum_congr rfl fun i hi => ?_
  unfold bead; rw [Nat.mod_eq_of_lt (mem_range.mp hi)]

lemma cp_bead (l : List Bool) :
    cp l = ∑ i ∈ range l.length, if bead l i = bead l (i + 1) then 1 else 0 := by
  cases l with
  | nil => rfl
  | cons a l =>
    change pr (a :: (l ++ [a])) = _
    rw [pr_sum, List.length_append, List.length_singleton, List.length_cons]
    have h : ∀ i ≤ l.length + 1, (a :: (l ++ [a])).getD i false = bead (a :: l) i := by
      intro i hi
      unfold bead
      rw [List.length_cons]
      rcases Nat.lt_or_eq_of_le hi with h | rfl
      · rw [Nat.mod_eq_of_lt h, ← List.cons_append, List.getD_append _ _ _ _ (by simpa using h)]
      · rw [Nat.mod_self, List.getD_cons_succ, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
        rfl
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [h i (by omega), h (i + 1) (by omega)]

lemma shift_sum (n : ℕ) (F : ℕ → ℤ) (h : ∀ i, F (i + n) = F i) :
    ∑ i ∈ range n, F (i + 1) = ∑ i ∈ range n, F i := by
  have h1 := sum_range_succ F n
  have h2 := sum_range_succ' F n
  have h3 := h 0
  rw [Nat.zero_add] at h3
  linarith

/-- Turquoise minus sapphire = (TT neighbors) minus (SS neighbors). -/
lemma balance (l : List Bool) : (l.count true : ℤ) - l.count false =
    ∑ i ∈ range l.length, (if bead l i = true ∧ bead l (i + 1) = true then (1 : ℤ) else 0) -
    ∑ i ∈ range l.length, (if bead l i = false ∧ bead l (i + 1) = false then (1 : ℤ) else 0) := by
  have h := shift_sum l.length (fun i => if bead l i = true then (1 : ℤ) else -1)
    (fun i => by rw [bead_per])
  have h1 : (l.count true : ℤ) - l.count false =
      ∑ i ∈ range l.length, if bead l i = true then (1 : ℤ) else -1 := by
    rw [count_bead, count_bead, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases bead l i <;> simp
  have h2 : 2 * (∑ i ∈ range l.length, (if bead l i = true ∧ bead l (i + 1) = true then (1 : ℤ) else 0) -
    ∑ i ∈ range l.length, (if bead l i = false ∧ bead l (i + 1) = false then (1 : ℤ) else 0)) =
      ∑ i ∈ range l.length, (if bead l i = true then (1 : ℤ) else -1) +
      ∑ i ∈ range l.length, (if bead l (i + 1) = true then (1 : ℤ) else -1) := by
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases bead l i <;> cases bead l (i + 1) <;> simp
  linarith

lemma N3.rot {l l' : List Bool} (h : N3 l) (hr : l ~r l') : N3 l' :=
  fun x r h' => h x r (hr.trans h')

lemma N3.bead {l : List Bool} (h : N3 l) (hl : 3 ≤ l.length) (i : ℕ) :
    ¬ (bead l i = bead l (i + 1) ∧ bead l (i + 1) = bead l (i + 2)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨r, hr⟩ := factor3 l i hl
  rw [← h2, ← h1] at hr
  exact h _ _ hr

/-- A removal next to a mark does not make three equal neighbors. -/
lemma N3.good {c : Bool} {r : List Bool} (h : N3 (c :: (!c) :: c :: c :: r)) : N3 (c :: r) := by
  intro x s hs
  obtain ⟨n, hn, e⟩ := List.isRotated_iff_mod.mp hs
  rw [List.rotate_eq_drop_append_take hn] at e
  have e2 := List.take_append_drop n (c :: r)
  generalize List.take n (c :: r) = A at e e2
  generalize List.drop n (c :: r) = B at e e2
  -- the circle is A ++ B and also B ++ A = x x x s
  have key : ∀ P Q, c :: (!c) :: c :: c :: r = P ++ (x :: x :: x :: Q) → False := fun P Q hh =>
    h x (Q ++ P) (by rw [hh]; exact List.isRotated_append)
  have key2 : ∀ P, c :: (!c) :: c :: c :: r = P ++ [x, x] → x = c → False := fun P hh hx => by
    rcases P with _ | ⟨p, P⟩
    · simp at hh
    · have hp : p = c := by simp only [List.cons_append, List.cons.injEq] at hh; exact hh.1.symm
      refine h x P ?_
      rw [hh, hp, ← hx]
      exact (List.isRotated_append (l := x :: P) (l' := [x, x]))
  rcases B with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, B⟩⟩⟩
  · simp only [List.nil_append, List.append_nil] at e e2
    rw [e] at e2
    exact key [c, !c, c] s (by rw [e2]; rfl)
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    rw [e] at e2
    simp only [List.cons_append, List.cons.injEq] at e2
    obtain ⟨rfl, e2⟩ := e2
    exact key [b0, !b0] (s ++ [b0]) (by rw [← e2]; rfl)
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    rw [e] at e2
    simp only [List.cons_append, List.cons.injEq] at e2
    obtain ⟨hx, e2⟩ := e2
    exact key2 (c :: (!c) :: c :: c :: s) (by rw [← e2]; rfl) hx
  · simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, e⟩ := e
    exact key (c :: (!c) :: c :: A) B (by simp only [List.cons_append]; rw [e2])

/-- A good move of color c: three beads next to a mark. -/
def GoodMove (c : Bool) (l : List Bool) : Prop :=
  ∃ r, l ~r (c :: (!c) :: c :: r) ∧ N3 r ∧ cp r + 1 = cp l

lemma good_right {c : Bool} {l r : List Bool} (h : N3 l) (hr : l ~r c :: (!c) :: c :: c :: r) :
    GoodMove c l := by
  refine ⟨c :: r, hr, (h.rot hr).good, ?_⟩
  rw [cp_rot hr]
  cases c <;> simp [cp, pr] <;> omega

lemma good_left {c : Bool} {l r : List Bool} (h : N3 l) (hr : l ~r c :: c :: (!c) :: c :: r) :
    GoodMove c l := by
  have h1 : l ~r c :: (!c) :: c :: (r ++ [c]) :=
    hr.trans (List.isRotated_append (l := [c]) (l' := c :: (!c) :: c :: r))
  -- the mirrored statement of `good`
  have h2 : l.reverse ~r c :: (!c) :: c :: c :: r.reverse := by
    refine hr.reverse.trans ?_
    have : (c :: c :: (!c) :: c :: r).reverse = r.reverse ++ [c, !c, c, c] := by simp
    rw [this]
    exact List.isRotated_append
  have h3 : N3 l.reverse := by
    intro x s hs
    have h4 := hs.reverse
    rw [List.reverse_reverse] at h4
    have h5 : (x :: x :: x :: s).reverse = s.reverse ++ [x, x, x] := by simp
    rw [h5] at h4
    exact h x s.reverse (h4.trans List.isRotated_append)
  have h4 := (h3.rot h2).good
  refine ⟨r ++ [c], h1, ?_, ?_⟩
  · intro x s hs
    have h5 := hs.reverse
    have h6 : (r ++ [c]).reverse = c :: r.reverse := by simp
    have h7 : (x :: x :: x :: s).reverse = s.reverse ++ [x, x, x] := by simp
    rw [h6, h7] at h5
    exact h4 x s.reverse (h5.trans List.isRotated_append)
  · rw [cp_rot hr, cp_rot1]
    cases c <;> simp [cp, pr] <;> omega

/-- Tasty's turn in a round: one more turquoise bead. -/
lemma tasty_step {l : List Bool} (h : N3 l) (hc : l.count true = l.count false + 1)
    (hl : 3 ≤ l.length) : GoodMove true l := by
  by_cases h4 : 4 ≤ l.length
  · by_contra hno
    have hb := balance l
    have hle : ∑ i ∈ range l.length, (if bead l i = true ∧ bead l (i + 1) = true then (1 : ℤ) else 0) ≤
        ∑ i ∈ range l.length, (if bead l (i + 2) = false ∧ bead l (i + 1 + 2) = false then (1 : ℤ) else 0) := by
      refine sum_le_sum fun i _ => ?_
      by_cases h1 : bead l i = true ∧ bead l (i + 1) = true
      · rw [ite_eq_left h1]
        have h2 : bead l (i + 2) = false := by
          have := h.bead hl i
          rw [h1.1, h1.2] at this
          simpa using this
        have h3 : bead l (i + 1 + 2) = false := by
          by_contra h3
          rw [Bool.not_eq_false] at h3
          obtain ⟨r, hr⟩ := factor4 l i h4
          rw [h1.1, h1.2, h2, h3] at hr
          exact hno (good_left h hr)
        rw [ite_eq_left ⟨h2, h3⟩]
      · rw [ite_eq_right h1]; split_ifs <;> norm_num
    have hs1 := shift_sum l.length (fun i => if bead l i = false ∧ bead l (i + 1) = false then (1 : ℤ) else 0)
      (fun i => by rw [bead_per, show i + l.length + 1 = i + 1 + l.length by ring, bead_per])
    have hs2 := shift_sum l.length (fun i => if bead l (i + 1) = false ∧ bead l (i + 1 + 1) = false then (1 : ℤ) else 0)
      (fun i => by
        rw [show i + l.length + 1 = i + 1 + l.length by ring, bead_per,
          show i + 1 + l.length + 1 = i + 1 + 1 + l.length by ring, bead_per])
    have e : ∀ i, i + 1 + 2 = i + 1 + 1 + 1 := fun i => rfl
    have e' : ∀ i, i + 2 = i + 1 + 1 := fun i => rfl
    simp only [e, e'] at hle
    beta_reduce at hs1 hs2
    rw [hc] at hb
    push_cast at hb
    linarith
  · have hl3 : l.length = 3 := by omega
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    · simp at hl
    · simp at hl
    · simp at hl
    · have h0 : N3 [] := fun x r hr => by simpa using hr.perm.length_eq
      refine ⟨[], ?_, h0, ?_⟩
      · cases a <;> cases b <;> cases c <;> first | (exfalso; revert hc; decide) | decide
      · cases a <;> cases b <;> cases c <;> first | (exfalso; revert hc; decide) | decide
    · simp at hl3

/-- Stacy's turn in a round. -/
lemma stacy_step {l : List Bool} (k : ℕ) (hk : 0 < k) (h : N3 l) (hT : l.count true = 3 * k)
    (hS : l.count false = 3 * k) (hm : cp l ≤ 2 * k) :
    ∃ r, l ~r (false :: true :: false :: r) ∧ N3 r ∧ cp r + 1 ≤ 2 * k := by
  have hlen : l.length = 6 * k := by
    have := List.count_not_add_count l true
    simp only [Bool.not_true] at this
    omega
  have hl : 3 ≤ l.length := by omega
  have h4 : 4 ≤ l.length := by omega
  by_cases h0 : cp l = 0
  · -- no marks: the colors alternate
    have hall : ∀ i, bead l i ≠ bead l (i + 1) := by
      have h1 := cp_bead l
      rw [h0] at h1
      have h2 := (sum_eq_zero_iff.mp h1.symm)
      intro i hi
      have h3 := h2 (i % l.length) (mem_range.mpr (Nat.mod_lt _ (by omega)))
      have h5 : bead l (i % l.length) = bead l (i % l.length + 1) := by
        have e1 : bead l (i % l.length) = bead l i := by unfold bead; rw [Nat.mod_mod]
        have e2 : bead l (i % l.length + 1) = bead l (i + 1) := by unfold bead; rw [Nat.mod_add_mod]
        rw [e1, e2, hi]
      rw [ite_eq_left h5] at h3
      omega
    obtain ⟨i, hi⟩ : ∃ i, bead l i = false := by
      by_contra hno
      push Not at hno
      exact hall 0 (by rw [Bool.eq_true_of_not_eq_false (hno 0), Bool.eq_true_of_not_eq_false (hno 1)])
    have h1 : bead l (i + 1) = true := by
      have := hall i; rw [hi] at this; simpa using this.symm
    have h2 : bead l (i + 2) = false := by
      have := hall (i + 1); rw [h1] at this; simpa using this.symm
    obtain ⟨r, hr⟩ := factor4 l i h4
    rw [hi, h1, h2] at hr
    refine ⟨_, hr, ?_, ?_⟩
    all_goals
      have h5 := (cp_move false (bead l (i + 3) :: r)).2 (by simp)
      have h6 := cp_rot hr
      rw [h0] at h6
      rw [Bool.not_false, ← h6] at h5
    · intro x s hs
      rw [cp_rot hs] at h5
      cases x <;> simp [cp, pr] at h5 <;> omega
    · omega
  · suffices hg : GoodMove false l by
      obtain ⟨r, h1, h2, h3⟩ := hg
      exact ⟨r, h1, h2, by omega⟩
    by_contra hno
    have hb := balance l
    rw [hT, hS, sub_self] at hb
    let A : ℕ → ℤ := fun i => if bead l i = true ∧ bead l (i + 1) = true then (1 : ℤ) else 0
    let B : ℕ → ℤ := fun i => if bead l i = false ∧ bead l (i + 1) = false then (1 : ℤ) else 0
    have hperB : ∀ i, B (i + l.length) = B i := fun i => by
      simp only [B]
      rw [bead_per, show i + l.length + 1 = i + 1 + l.length by ring, bead_per]
    have hperA : ∀ i, A (i + l.length) = A i := fun i => by
      simp only [A]
      rw [bead_per, show i + l.length + 1 = i + 1 + l.length by ring, bead_per]
    have f4 : ∀ i, ∃ r, l ~r bead l i :: bead l (i + 1) :: bead l (i + 1 + 1) :: bead l (i + 1 + 1 + 1) :: r :=
      fun i => factor4 l i h4
    have n3 : ∀ i, ¬ (bead l i = bead l (i + 1) ∧ bead l (i + 1) = bead l (i + 1 + 1)) := fun i => h.bead hl i
    -- after SS comes TT
    have hBA : ∀ i, bead l i = false → bead l (i + 1) = false →
        bead l (i + 1 + 1) = true ∧ bead l (i + 1 + 1 + 1) = true := by
      intro i h1 h2
      have h3 : bead l (i + 1 + 1) = true := by
        have := n3 i
        rw [h1, h2] at this
        simpa using this
      refine ⟨h3, ?_⟩
      by_contra h5
      rw [Bool.not_eq_true] at h5
      obtain ⟨r, hr⟩ := f4 i
      rw [h1, h2, h3, h5] at hr
      exact hno (good_left h hr)
    -- before SS comes TT
    have hle : ∀ i ∈ range l.length, B (i + 1 + 1) ≤ A i := by
      intro i _
      simp only [A, B]
      by_cases h1 : bead l (i + 1 + 1) = false ∧ bead l (i + 1 + 1 + 1) = false
      · have h2 : bead l (i + 1) = true := by
          have := n3 (i + 1)
          rw [h1.1, h1.2] at this
          simpa using this
        have h3 : bead l i = true := by
          by_contra h5
          rw [Bool.not_eq_true] at h5
          obtain ⟨r, hr⟩ := f4 i
          rw [h5, h2, h1.1, h1.2] at hr
          exact hno (good_right h hr)
        rw [ite_eq_left h1, ite_eq_left ⟨h3, h2⟩]
      · rw [ite_eq_right h1]; split_ifs <;> norm_num
    have hs1 := shift_sum l.length B hperB
    have hs2 := shift_sum l.length (fun i => B (i + 1)) fun i => by
      rw [show i + l.length + 1 = i + 1 + l.length by ring, hperB]
    have heq := (sum_eq_sum_iff_of_le hle).mp (by
      change 0 = ∑ i ∈ range l.length, A i - ∑ i ∈ range l.length, B i at hb
      beta_reduce at hs2
      linarith)
    have hAB : ∀ i, B (i + 1 + 1) = A i := by
      intro i
      have h1 := heq (i % l.length) (mem_range.mpr (Nat.mod_lt _ (by omega)))
      have hm : ∀ (F : ℕ → ℤ), (∀ i, F (i + l.length) = F i) → ∀ i t, F (i + l.length * t) = F i := by
        intro F hF i t
        induction t with
        | zero => rfl
        | succ t ih => rw [← ih, ← hF (i + l.length * t)]; congr 1; ring
      have h2 := hm A hperA (i % l.length) (i / l.length)
      have h3 := hm B hperB (i % l.length + 1 + 1) (i / l.length)
      have h5 := Nat.mod_add_div i l.length
      rw [h5] at h2
      rw [show i % l.length + 1 + 1 + l.length * (i / l.length) = i + 1 + 1 by omega] at h3
      rw [h2, h3, h1]
    -- marks repeat with period 2
    have hstep : ∀ i, bead l i = bead l (i + 1) → bead l (i + 1 + 1) = bead l (i + 1 + 1 + 1) := by
      intro i hi
      cases h1 : bead l i with
      | false =>
        obtain ⟨h2, h3⟩ := hBA i h1 (by rw [← hi, h1])
        rw [h2, h3]
      | true =>
        have h2 := hAB i
        simp only [A, B] at h2
        rw [ite_eq_left (⟨h1, by rw [← hi, h1]⟩ : bead l i = true ∧ bead l (i + 1) = true)] at h2
        by_contra h3
        rw [ite_eq_right (fun h => h3 (h.1.trans h.2.symm))] at h2
        norm_num at h2
    have hsteps : ∀ t i, bead l i = bead l (i + 1) → bead l (i + 2 * t) = bead l (i + 2 * t + 1) := by
      intro t
      induction t with
      | zero => intro i hi; exact hi
      | succ t ih => intro i hi; exact hstep _ (ih i hi)
    obtain ⟨j, hj⟩ : ∃ j, bead l j = bead l (j + 1) := by
      by_contra hc
      push Not at hc
      refine h0 ((cp_bead l).trans (sum_eq_zero fun i _ => ite_eq_right (hc i)))
    have hbp : ∀ i t, bead l (i + l.length * t) = bead l i := by
      intro i t; unfold bead; rw [Nat.add_mul_mod_self_left]
    have hev : ∀ i, i % 2 = j % 2 → bead l i = bead l (i + 1) := by
      intro i hi
      have h1 := hsteps ((i + l.length * j - j) / 2) j hj
      have h2 : j ≤ l.length * j := Nat.le_mul_of_pos_left j (by omega)
      have h3 : l.length * j = 2 * (3 * k * j) := by rw [hlen]; ring
      rw [show j + 2 * ((i + l.length * j - j) / 2) = i + l.length * j by omega,
        show i + l.length * j + 1 = i + 1 + l.length * j by ring, hbp, hbp] at h1
      exact h1
    let M : ℕ → ℤ := fun i => if bead l i = bead l (i + 1) then 1 else 0
    have hM : (cp l : ℤ) = ∑ i ∈ range l.length, M i := by
      rw [cp_bead, Nat.cast_sum]
      exact sum_congr rfl fun i _ => by simp only [M]; split_ifs <;> rfl
    have hM2 := shift_sum l.length M fun i => by
      simp only [M]
      rw [bead_per, show i + l.length + 1 = i + 1 + l.length by ring, bead_per]
    have hM3 : ∑ _i ∈ range l.length, (1 : ℤ) ≤ ∑ i ∈ range l.length, (M i + M (i + 1)) := by
      refine sum_le_sum fun i _ => ?_
      have h1 : ∀ i, 0 ≤ M i := fun i => by simp only [M]; split_ifs <;> norm_num
      by_cases h2 : i % 2 = j % 2
      · have : M i = 1 := ite_eq_left (hev i h2)
        have := h1 (i + 1)
        linarith
      · have : M (i + 1) = 1 := ite_eq_left (hev (i + 1) (by omega))
        have := h1 i
        linarith
    rw [sum_add_distrib, hM2, ← hM, sum_const, card_range, hlen] at hM3
    simp only [nsmul_eq_mul, mul_one] at hM3
    push_cast at hM3
    have : (cp l : ℤ) ≤ 2 * k := by exact_mod_cast hm
    have : (0 : ℤ) < k := by exact_mod_cast hk
    linarith

lemma few_marks_win : ∀ k (l : List Bool), l.count true = 3 * k → l.count false = 3 * k → N3 l →
    cp l ≤ 2 * k → Wins false (2 * k) (l : Cycle Bool) := by
  intro k
  induction k with
  | zero =>
    intro l h1 h2 _ _
    have := List.count_not_add_count l true
    simp only [Bool.not_true] at this
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [this]; rfl
  | succ k ih =>
    intro l h1 h2 h3 h4
    obtain ⟨r, r1, r2, r3⟩ := stacy_step (k + 1) (by omega) h3 h1 h2 h4
    have c1 := r1.perm.count_eq true
    have c2 := r1.perm.count_eq false
    simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ite_false, ite_true,
      Bool.true_eq_false, add_zero, reduceCtorEq] at c1 c2
    have hrl := List.count_not_add_count r true
    simp only [Bool.not_true] at hrl
    obtain ⟨s, s1, s2, s3⟩ := tasty_step r2 (by omega) (by omega)
    have d1 := s1.perm.count_eq true
    have d2 := s1.perm.count_eq false
    simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ite_false, ite_true, Bool.not_true,
      Bool.true_eq_false, add_zero, reduceCtorEq] at d1 d2
    exact ⟨r, Cycle.coe_eq_coe.mpr r1, s, Cycle.coe_eq_coe.mpr s1,
      ih s (by omega) (by omega) s2 (by omega)⟩

/-- The hypotheses of `tst2019_p5` are satisfiable: the alternating necklace with 6 beads. -/
theorem tst2019_p5_example : ∃ C : Cycle Bool, (C.toMultiset).count true = 3 * 1 ∧
    (C.toMultiset).count false = 3 * 1 ∧
    (∀ (x : Bool) (l : List Bool), C ≠ ((x :: x :: x :: l : List Bool) : Cycle Bool)) ∧
    Wins true (2 * 1) C := by
  refine ⟨(([true, false, true, false, true, false] : List Bool) : Cycle Bool), rfl, rfl, ?_,
    [false, true, false], rfl, [], rfl, rfl⟩
  intro x l h
  have h1 := cp_rot (Cycle.coe_eq_coe.mp h)
  have h2 : cp [true, false, true, false, true, false] = 0 := rfl
  rw [h2] at h1
  simp only [cp, pr, List.cons_append, ite_true] at h1
  omega

/-- USA TST 2019 Problem 5. The necklace is a circular list C of beads, `true` = turquoise,
`false` = sapphire, with 3n beads of each color and no three consecutive beads x, x, x. On a turn
Tasty (`true`) removes consecutive beads T, S, T, and Stacy (`false`) removes S, T, S; the turns
alternate. `Wins c (2n) C` says that they can remove all the beads in 2n turns when the player of
color c goes first. If they can win with Tasty going first, they can win with Stacy going first. -/
theorem tst2019_p5 (n : ℕ) (_hn : 0 < n) (C : Cycle Bool)
    (hT : (C.toMultiset).count true = 3 * n) (hS : (C.toMultiset).count false = 3 * n)
    (h3 : ∀ (x : Bool) (l : List Bool), C ≠ ((x :: x :: x :: l : List Bool) : Cycle Bool))
    (hwin : Wins true (2 * n) C) : Wins false (2 * n) C := by
  obtain ⟨l, rfl⟩ : ∃ l : List Bool, C = (l : Cycle Bool) := (Quot.exists_rep C).imp fun _ h => h.symm
  rw [Cycle.coe_toMultiset, Multiset.coe_count] at hT hS
  exact few_marks_win n l hT hS (fun x r hr => h3 x r (Cycle.coe_eq_coe.mpr hr))
    (win_marks _ _ _ hwin)

#print axioms tst2019_p5
