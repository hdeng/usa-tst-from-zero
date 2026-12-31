import Mathlib

open Finset

/-! ### The moving window

Unroll the pond to the numbers 0, 1, 2, …; from pad `i` a frog jumps to `i + d i`. At time `g` look at
the pads `g, g+1, …, g+4`: which of them have been reached by a jump from a pad before `g`? The answer
is a list of five numbers: 0 for "no", and otherwise the label of the frog trip that landed there. -/

/-- The frog on pad 0 of the window jumps by d, and the window moves on by one pad. -/
def step (s : List ℕ) (d : ℕ) : List ℕ :=
  match s with
  | [a0, a1, a2, a3, a4] =>
    if d = 2 then [a1, a0, a3, a4, 0] else if d = 3 then [a1, a2, a0, a4, 0] else [a1, a2, a3, a4, a0]
  | _ => []

/-- The window can go on for k more steps. -/
def alive : ℕ → List ℕ → Bool
  | 0, s => s.getD 0 0 != 0
  | k + 1, s => (s.getD 0 0 != 0) &&
      ([2, 3, 5].any fun d => (s.getD d 0 == 0) && alive k (step s d))

def bits : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (bits n).flatMap fun l => [0 :: l, 1 :: l]

def boolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolLists n).flatMap fun l => [false :: l, true :: l]

/-- Exactly the first L pads of the window are taken. -/
def contig (L : ℕ) (s : List ℕ) : Bool :=
  (List.range 5).all fun o => (s.getD o 0 != 0) == decide (o < L)

def start (L : ℕ) : List ℕ := (List.range 5).map fun o => if o < L then o + 1 else 0

def per (L : ℕ) : ℕ := if L = 2 then 2 else if L = 5 then 5 else 1

/-- All labelled windows that occur, with the time modulo `per L`. -/
def R (L : ℕ) : List (ℕ × List ℕ) :=
  if L = 2 then [(0, [1, 2, 0, 0, 0]), (1, [2, 1, 0, 0, 0])]
  else if L = 3 then [(0, [1, 2, 3, 0, 0]), (0, [2, 3, 1, 0, 0]), (0, [2, 3, 0, 0, 1]),
    (0, [3, 1, 2, 0, 0]), (0, [3, 1, 0, 0, 2]), (0, [3, 2, 0, 1, 0]), (0, [1, 2, 0, 0, 3]),
    (0, [1, 3, 0, 2, 0]), (0, [2, 1, 0, 3, 0])]
  else if L = 4 then [(0, [1, 2, 3, 4, 0]), (0, [2, 3, 4, 0, 1]), (0, [3, 4, 2, 1, 0]),
    (0, [3, 4, 0, 1, 2]), (0, [4, 2, 1, 0, 3]), (0, [4, 3, 1, 2, 0]), (0, [2, 1, 4, 3, 0]),
    (0, [2, 1, 0, 3, 4]), (0, [3, 1, 2, 0, 4]), (0, [1, 4, 3, 0, 2]), (0, [1, 2, 0, 4, 3]),
    (0, [4, 3, 0, 2, 1])]
  else [(0, [1, 2, 3, 4, 5]), (1, [2, 3, 4, 5, 1]), (2, [3, 4, 5, 1, 2]), (3, [4, 5, 1, 2, 3]),
    (4, [5, 1, 2, 3, 4])]

lemma chk1 : ∀ s ∈ bits 5, alive 5 s = true → (∃ L ∈ [2, 3, 4, 5], contig L s = true) ∨
    ∀ d ∈ [2, 3, 5], s.getD d 0 = 0 → alive 5 (step s d) = true →
      (∃ L ∈ [2, 3, 4, 5], contig L (step s d) = true) ∨
      ∀ e ∈ [2, 3, 5], (step s d).getD e 0 = 0 → alive 5 (step (step s d) e) = true →
        ∃ L ∈ [2, 3, 4, 5], contig L (step (step s d) e) = true := by decide +kernel

lemma chk2 : ∀ L ∈ [2, 3, 4, 5], ∀ rs ∈ R L, ∀ d ∈ [2, 3, 5], rs.2.getD d 0 = 0 →
    alive 5 (step rs.2 d) = true → ((rs.1 + 1) % per L, step rs.2 d) ∈ R L := by decide +kernel

lemma chk3 : ∀ L ∈ [2, 3, 4, 5], (0, start L) ∈ R L ∧ ∀ rs ∈ R L, ∀ o ∈ List.range 5,
    rs.2.getD o 0 ≤ L := by decide +kernel

/-- After the whole round: with exactly two routes there are two trips in each. -/
lemma chk4 : ∀ L ∈ [2, 3, 4, 5], ∀ rs ∈ R L, rs.1 = 2025 % per L → contig L rs.2 = true →
    ∀ κ ∈ boolLists 5,
    (∀ j ∈ List.range L, κ.getD (rs.2.getD j 0 - 1) false = κ.getD j false) →
    (∃ j ∈ List.range L, κ.getD j false = true) → (∃ j ∈ List.range L, κ.getD j false = false) →
    (∀ P ∈ boolLists 5,
      (∀ j ∈ List.range L, P.getD (rs.2.getD j 0 - 1) false = P.getD j false) →
      ∀ j ∈ List.range L, ∀ k ∈ List.range L, κ.getD j false = κ.getD k false →
        P.getD j false = P.getD k false) →
    ((List.range 5).filter fun o => decide (o < L) && κ.getD o false).length = 2 := by decide +kernel

lemma step_get (a0 a1 a2 a3 a4 d o : ℕ) (hd : d = 2 ∨ d = 3 ∨ d = 5) (ho : o < 5) :
    (step [a0, a1, a2, a3, a4] d).getD o 0 =
      if o + 1 = d then a0 else [a0, a1, a2, a3, a4].getD (o + 1) 0 := by
  rcases hd with rfl | rfl | rfl <;> interval_cases o <;> rfl

/-- The window list tells the truth at time g. -/
def Win (d : ℕ → ℕ) (g : ℕ) (s : List ℕ) : Prop :=
  (∃ a0 a1 a2 a3 a4, s = [a0, a1, a2, a3, a4]) ∧
  ∀ o < 5, s.getD o 0 ≠ 0 ↔ ∃ i < g, i + d i = g + o

section
variable {d : ℕ → ℕ} (hd : ∀ i, d i = 2 ∨ d i = 3 ∨ d i = 5)
  (hinj : ∀ i j, i + d i = j + d j → i = j) (hsurj : ∀ j, 5 ≤ j → ∃ i, i + d i = j)
include hd hinj hsurj

lemma inv_step {g : ℕ} {s : List ℕ} (hg : 5 ≤ g) (h : Win d g s) :
    Win d (g + 1) (step s (d g)) ∧ s.getD (d g) 0 = 0 ∧ s.getD 0 0 ≠ 0 := by
  obtain ⟨⟨a0, a1, a2, a3, a4, rfl⟩, h⟩ := h
  have h0 : a0 ≠ 0 := by
    refine (h 0 (by omega)).mpr ?_
    obtain ⟨i, hi⟩ := hsurj g hg
    exact ⟨i, by have := hd i; omega, hi⟩
  refine ⟨⟨?_, fun o ho => ?_⟩, ?_, h0⟩
  · rcases hd g with e | e | e <;> rw [e] <;> exact ⟨_, _, _, _, _, rfl⟩
  · rw [step_get _ _ _ _ _ _ _ (hd g) ho]
    by_cases e : o + 1 = d g
    · rw [ite_eq_left e]
      exact ⟨fun _ => ⟨g, by omega, by omega⟩, fun _ => h0⟩
    · rw [ite_eq_right e]
      by_cases ho4 : o + 1 < 5
      · rw [h (o + 1) ho4]
        constructor
        · rintro ⟨i, h1, h2⟩; exact ⟨i, by omega, by omega⟩
        · rintro ⟨i, h1, h2⟩
          have : i ≠ g := by rintro rfl; omega
          exact ⟨i, by omega, by omega⟩
      · obtain rfl : o = 4 := by omega
        refine ⟨fun h => absurd rfl h, ?_⟩
        rintro ⟨i, h1, h2⟩
        exfalso
        have : i ≠ g := by rintro rfl; omega
        have := hd i
        omega
  · by_contra h1
    have h5 : d g < 5 := by
      rcases hd g with e | e | e
      · omega
      · omega
      · rw [e] at h1; exact absurd rfl h1
    obtain ⟨i, h2, h3⟩ := (h _ h5).mp h1
    have := hinj i g h3
    omega

lemma inv_alive : ∀ k g s, 5 ≤ g → Win d g s → alive k s = true := by
  intro k
  induction k with
  | zero =>
    intro g s hg h
    have := (inv_step hd hinj hsurj hg h).2.2
    simp only [alive, bne_iff_ne]; exact this
  | succ k ih =>
    intro g s hg h
    obtain ⟨h1, h2, h3⟩ := inv_step hd hinj hsurj hg h
    simp only [alive, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq]
    refine ⟨h3, d g, ?_, h2, ih _ _ (by omega) h1⟩
    have := hd g
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact this

/-- At some time the taken pads of the window are neighbors. -/
lemma find_start : ∃ g0, 5 ≤ g0 ∧ ∃ L ∈ [2, 3, 4, 5], ∀ o < 5, o < L ↔ ∃ i < g0, i + d i = g0 + o := by
  classical
  let f : ℕ → ℕ := fun o => if ∃ i < 5, i + d i = 5 + o then 1 else 0
  have hf : ∀ o, f o = 0 ∨ f o = 1 := fun o => by simp only [f]; split_ifs <;> simp
  have hf' : ∀ o, f o ≠ 0 ↔ ∃ i < 5, i + d i = 5 + o := fun o => by simp only [f]; split_ifs with h <;> simp [h]
  have hs : Win d 5 [f 0, f 1, f 2, f 3, f 4] := by
    refine ⟨⟨_, _, _, _, _, rfl⟩, fun o ho => ?_⟩
    rw [← hf']
    interval_cases o <;> rfl
  have hmem : [f 0, f 1, f 2, f 3, f 4] ∈ bits 5 := by
    rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;> rcases hf 2 with h2 | h2 <;>
      rcases hf 3 with h3 | h3 <;> rcases hf 4 with h4 | h4 <;> rw [h0, h1, h2, h3, h4] <;> decide
  have hmd : ∀ g, d g ∈ [2, 3, 5] := fun g => by
    have := hd g
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact this
  have fin : ∀ g s, 5 ≤ g → Win d g s → (∃ L ∈ [2, 3, 4, 5], contig L s = true) →
      ∃ g0, 5 ≤ g0 ∧ ∃ L ∈ [2, 3, 4, 5], ∀ o < 5, o < L ↔ ∃ i < g0, i + d i = g0 + o := by
    rintro g s hg h ⟨L, hL, hc⟩
    refine ⟨g, hg, L, hL, fun o ho => ?_⟩
    rw [← h.2 o ho]
    simp only [contig, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
    have := hc o ho
    rw [← decide_eq_true_iff (p := o < L), ← this, bne_iff_ne]
  have al := inv_alive hd hinj hsurj
  obtain ⟨i1, v1, -⟩ := inv_step hd hinj hsurj le_rfl hs
  obtain ⟨i2, v2, -⟩ := inv_step hd hinj hsurj (by omega) i1
  rcases chk1 _ hmem (al 5 _ _ le_rfl hs) with h | h
  · exact fin _ _ le_rfl hs h
  · rcases h _ (hmd 5) v1 (al 5 _ _ (by omega) i1) with h | h
    · exact fin _ _ (by omega) i1 h
    · exact fin _ _ (by omega) i2 (h _ (hmd _) v2 (al 5 _ _ (by omega) i2))
end

/-- The window at time g0 + k. -/
def run (d : ℕ → ℕ) (g0 L : ℕ) : ℕ → List ℕ
  | 0 => start L
  | k + 1 => step (run d g0 L k) (d (g0 + k))

lemma start_get (L o : ℕ) (ho : o < 5) : (start L).getD o 0 = if o < L then o + 1 else 0 := by
  unfold start
  interval_cases o <;> rfl

lemma F_step (x : ℕ → ℕ) (y : ℕ → Bool) (G d : ℕ) (hd : d = 2 ∨ d = 3 ∨ d = 5) (h1 : x d = 0)
    (h2 : x 0 ≠ 0) (h3 : y d = y 0) (h5 : x 5 = 0) :
    ∑ o ∈ range 5, (if (if o + 1 = d then x 0 else x (o + 1)) ≠ 0 ∧ y (o + 1) = true
      then G + (o + 1) else 0) =
    (∑ o ∈ range 5, if x o ≠ 0 ∧ y o = true then G + o else 0) + if y 0 then d else 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rcases hd with rfl | rfl | rfl <;> cases h0 : y 0 <;> rw [h0] at h3 <;>
    simp [h1, h2, h3, h0, h5] <;> omega

lemma core (N : ℕ) (hN : N = 2025) (d : ℕ → ℕ) (c : ℕ → Bool) (hd : ∀ i, d i = 2 ∨ d i = 3 ∨ d i = 5)
    (hinj : ∀ i j, i + d i = j + d j → i = j) (hsurj : ∀ j, 5 ≤ j → ∃ i, i + d i = j)
    (hdper : ∀ i, d (i + N) = d i) (hcper : ∀ i, c (i + N) = c i)
    (hcol : ∀ i, c (i + d i) = c i) (hA : ∃ i, c i = true) (hB : ∃ i, c i = false)
    (htrans : ∀ g (Q : ℕ → Bool), (∀ i, g ≤ i → Q (i + N) = Q i) →
      (∀ i, g ≤ i → Q (i + d i) = Q i) → ∀ i j, g ≤ i → g ≤ j → c i = c j → Q i = Q j) :
    ∑ i ∈ range N, (if c i then d i else 0) = N * 2 := by
  obtain ⟨g0, hg0, L, hL, hw⟩ := find_start hd hinj hsurj
  have hL5 : L ≤ 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL; omega
  have hmd : ∀ g, d g ∈ [2, 3, 5] := fun g => by
    have := hd g
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact this
  let r := run d g0 L
  have r1 : ∀ k, r (k + 1) = step (r k) (d (g0 + k)) := fun k => rfl
  have hI : ∀ k, Win d (g0 + k) (r k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨_, _, _, _, _, rfl⟩, fun o ho => ?_⟩
      change (start L).getD o 0 ≠ 0 ↔ _
      rw [Nat.add_zero, start_get L o ho, ← hw o ho]
      split_ifs with h <;> simp [h]
    | succ k ih => exact (inv_step hd hinj hsurj (by omega) ih).1
  have hval : ∀ k, (r k).getD (d (g0 + k)) 0 = 0 := fun k => (inv_step hd hinj hsurj (by omega) (hI k)).2.1
  have hpos : ∀ k, (r k).getD 0 0 ≠ 0 := fun k => (inv_step hd hinj hsurj (by omega) (hI k)).2.2
  have hget : ∀ k o, o < 5 → (r (k + 1)).getD o 0 =
      if o + 1 = d (g0 + k) then (r k).getD 0 0 else (r k).getD (o + 1) 0 := by
    intro k o ho
    obtain ⟨⟨a0, a1, a2, a3, a4, e⟩, -⟩ := hI k
    rw [r1, e, step_get _ _ _ _ _ _ _ (hd _) ho]; rfl
  have h5 : ∀ k o, 5 ≤ o → (r k).getD o 0 = 0 := by
    intro k o ho
    obtain ⟨⟨a0, a1, a2, a3, a4, e⟩, -⟩ := hI k
    rw [e]; exact List.getD_eq_default _ _ (by simpa using ho)
  have hR : ∀ k, (k % per L, r k) ∈ R L := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mod]; exact (chk3 L hL).1
    | succ k ih =>
      have h := chk2 L hL _ ih (d (g0 + k)) (hmd _) (hval k)
        (inv_alive hd hinj hsurj 5 _ _ (by omega) (hI (k + 1)))
      rwa [Nat.mod_add_mod] at h
  have hle : ∀ k o, o < 5 → (r k).getD o 0 ≤ L := fun k o ho =>
    (chk3 L hL).2 _ (hR k) o (List.mem_range.mpr ho)
  have r0 : ∀ o, o < L → (r 0).getD o 0 = o + 1 := fun o ho =>
    (start_get L o (by omega)).trans (ite_eq_left ho)
  -- labels do not change while the window moves
  have hslide : ∀ o k, (r k).getD o 0 ≠ 0 → (r (k + o)).getD 0 0 = (r k).getD o 0 := by
    intro o
    induction o with
    | zero => intro k _; rfl
    | succ o ih =>
      intro k h
      have ho : o + 1 < 5 := by by_contra hc; exact h (h5 k _ (by omega))
      have hne : o + 1 ≠ d (g0 + k) := fun e => h (by rw [e]; exact hval k)
      have e := hget k o (by omega)
      rw [ite_eq_right hne] at e
      rw [← e, show k + (o + 1) = k + 1 + o by ring]
      exact ih (k + 1) (by rw [e]; exact h)
  have hlabd : ∀ k, (r (k + d (g0 + k))).getD 0 0 = (r k).getD 0 0 := by
    intro k
    obtain ⟨o, ho⟩ : ∃ o, d (g0 + k) = o + 1 := ⟨d (g0 + k) - 1, by have := hd (g0 + k); omega⟩
    have ho5 : o < 5 := by have := hd (g0 + k); omega
    have e := hget k o ho5
    rw [ite_eq_left ho.symm] at e
    rw [ho, show k + (o + 1) = k + 1 + o by ring, hslide o (k + 1) (by rw [e]; exact hpos k), e]
  -- colors follow labels
  have hK : ∀ k o, o < 5 → (r k).getD o 0 ≠ 0 → c (g0 + k + o) = c (g0 + ((r k).getD o 0 - 1)) := by
    intro k
    induction k with
    | zero =>
      intro o ho h
      have : o < L := by
        by_contra hc
        exact h ((start_get L o ho).trans (ite_eq_right hc))
      rw [r0 o this, Nat.add_sub_cancel, Nat.add_zero]
    | succ k ih =>
      intro o ho h
      rw [hget k o ho] at h ⊢
      by_cases e : o + 1 = d (g0 + k)
      · rw [ite_eq_left e, ← ih 0 (by omega) (hpos k)]
        exact (congrArg c (by rw [← e]; ring)).trans (hcol (g0 + k))
      · rw [ite_eq_right e] at h ⊢
        have ho : o + 1 < 5 := by by_contra hc; exact h (h5 k _ (by omega))
        rw [← ih _ ho h]
        congr 1; ring
  -- after one round
  have hround : ∀ o < 5, (r N).getD o 0 ≠ 0 ↔ o < L := by
    intro o ho
    rw [(hI N).2 o ho, hw o ho]
    constructor
    · rintro ⟨i, h1, h2⟩
      have h3 := hd i
      obtain ⟨j, rfl⟩ : ∃ j, i = j + N := ⟨i - N, by omega⟩
      rw [hdper] at h2
      exact ⟨j, by omega, by omega⟩
    · rintro ⟨i, h1, h2⟩
      exact ⟨i + N, by omega, by rw [hdper]; omega⟩
  have hπ : ∀ k o, o < 5 → (r k).getD o 0 ≠ 0 →
      (r (N + k)).getD o 0 = (r N).getD ((r k).getD o 0 - 1) 0 := by
    intro k
    induction k with
    | zero =>
      intro o ho h
      have : o < L := by
        by_contra hc
        exact h ((start_get L o ho).trans (ite_eq_right hc))
      rw [r0 o this, Nat.add_sub_cancel, Nat.add_zero]
    | succ k ih =>
      intro o ho h
      have e2 : d (g0 + (N + k)) = d (g0 + k) := by
        rw [← hdper (g0 + k)]; congr 1; ring
      rw [← Nat.add_assoc, hget _ o ho, e2]
      rw [hget k o ho] at h ⊢
      by_cases e : o + 1 = d (g0 + k)
      · rw [ite_eq_left e, ite_eq_left e, ih 0 (by omega) (hpos k)]
      · rw [ite_eq_right e] at h ⊢
        rw [ite_eq_right e]
        have ho : o + 1 < 5 := by by_contra hc; exact h (h5 k _ (by omega))
        exact ih _ ho h
  -- the finite check
  let κ : List Bool := [c (g0 + 0), c (g0 + 1), c (g0 + 2), c (g0 + 3), c (g0 + 4)]
  have hκ : ∀ o < 5, κ.getD o false = c (g0 + o) := by
    intro o ho; interval_cases o <;> rfl
  have hbl : ∀ b0 b1 b2 b3 b4 : Bool, [b0, b1, b2, b3, b4] ∈ boolLists 5 := by decide +kernel
  have hex : ∀ b, (∃ i, c i = b) → ∃ j ∈ List.range L, κ.getD j false = b := by
    rintro b ⟨i, hi⟩
    have h1 : ∀ t, c (i + N * t) = b := by
      intro t
      induction t with
      | zero => exact hi
      | succ t ih => rw [← ih, ← hcper (i + N * t)]; congr 1; ring
    obtain ⟨k, hk⟩ : ∃ k, i + N * g0 = g0 + k := ⟨i + N * g0 - g0, by
      have := Nat.le_mul_of_pos_left g0 (by omega : 0 < N)
      omega⟩
    have h2 := hK k 0 (by omega) (hpos k)
    have h3 := hle k 0 (by omega)
    have h4 := hpos k
    refine ⟨(r k).getD 0 0 - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [hκ _ (by omega), ← h2, Nat.add_zero, ← hk]; exact h1 g0
  have hcount := chk4 L hL _ (hR N) (by rw [hN]) (by
      simp only [contig, List.all_eq_true, List.mem_range, beq_iff_eq]
      intro o ho
      rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff]
      exact hround o ho) κ (hbl _ _ _ _ _) (by
      intro j hj
      have hj := List.mem_range.mp hj
      have h1 := (hround j (by omega)).mpr hj
      have h2 := hle N j (by omega)
      change κ.getD ((r N).getD j 0 - 1) false = κ.getD j false
      rw [hκ _ (by omega), hκ _ (by omega), ← hK N j (by omega) h1, ← hcper (g0 + j)]
      congr 1; ring) (hex _ hA) (hex _ hB) (by
      intro P _ hP j hj k hk hjk
      have hj := List.mem_range.mp hj
      have hk := List.mem_range.mp hk
      rw [hκ _ (by omega), hκ _ (by omega)] at hjk
      have hlab : ∀ j < L, (r j).getD 0 0 = j + 1 := by
        intro j hj
        have := hslide j 0 (by rw [r0 j hj]; omega)
        rw [r0 j hj, Nat.zero_add] at this
        exact this
      have := htrans g0 (fun i => P.getD ((r (i - g0)).getD 0 0 - 1) false) (by
          intro i hi
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
          beta_reduce
          rw [show g0 + k + N - g0 = N + k by omega, Nat.add_sub_cancel_left,
            hπ k 0 (by omega) (hpos k)]
          have h3 := hle k 0 (by omega)
          have h4 := hpos k
          exact hP _ (List.mem_range.mpr (by omega))) (by
          intro i hi
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
          beta_reduce
          rw [show g0 + k + d (g0 + k) - g0 = k + d (g0 + k) by omega, Nat.add_sub_cancel_left,
            hlabd k]) (g0 + j) (g0 + k) (by omega) (by omega) hjk
      beta_reduce at this
      rwa [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, hlab j hj, hlab k hk] at this)
  -- the total distance
  let F : ℕ → ℕ := fun k => ∑ o ∈ range 5,
    if (r k).getD o 0 ≠ 0 ∧ c (g0 + k + o) = true then g0 + k + o else 0
  have hF : ∀ k, F (k + 1) = F k + if c (g0 + k) then d (g0 + k) else 0 := by
    intro k
    have h := F_step (fun o => (r k).getD o 0) (fun o => c (g0 + k + o)) (g0 + k) (d (g0 + k))
      (hd _) (hval k) (hpos k) (hcol _) (h5 k 5 le_rfl)
    beta_reduce at h
    refine Eq.trans ?_ h
    refine sum_congr rfl fun o ho => ?_
    rw [hget k o (mem_range.mp ho), show g0 + (k + 1) + o = g0 + k + (o + 1) by ring]
  have hFs : ∀ k, F k = F 0 + ∑ i ∈ range k, if c (g0 + i) then d (g0 + i) else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [hF, ih, sum_range_succ, add_assoc]
  have hF0 : F N = F 0 + N * 2 := by
    rw [← hcount]
    have e1 : ∀ o, c (g0 + N + o) = c (g0 + o) := fun o => by
      rw [← hcper (g0 + o)]; congr 1; ring
    have e2 : ∀ o < 5, (r 0).getD o 0 ≠ 0 ↔ o < L := fun o ho => by
      change (start L).getD o 0 ≠ 0 ↔ _
      rw [start_get L o ho]; split_ifs with h <;> simp [h]
    have e3 : ((List.range 5).filter fun o => decide (o < L) && κ.getD o false).length =
        ∑ o ∈ range 5, if o < L ∧ c (g0 + o) = true then 1 else 0 := by
      rw [← Finset.card_filter]
      change _ = Multiset.card (Multiset.filter _ (Multiset.range 5))
      rw [← Multiset.coe_range, Multiset.filter_coe, Multiset.coe_card]
      congr 1
    rw [e3, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun o ho => ?_
    have ho := mem_range.mp ho
    simp only [hround o ho, e2 o ho, e1, Nat.add_zero]
    split_ifs <;> omega
  have hshift : ∀ g, ∑ i ∈ range N, (if c (g + i) then d (g + i) else 0) =
      ∑ i ∈ range N, (if c i then d i else 0) := by
    intro g
    induction g with
    | zero => simp only [Nat.zero_add]
    | succ g ih =>
      rw [← ih]
      have h1 := sum_range_succ (fun i => if c (g + i) then d (g + i) else 0) N
      have h2 := sum_range_succ' (fun i => if c (g + i) then d (g + i) else 0) N
      rw [h1] at h2
      beta_reduce at h2
      rw [hdper, hcper, Nat.add_zero] at h2
      have h3 := Nat.add_right_cancel h2
      rw [h3]
      refine sum_congr rfl fun i _ => ?_
      rw [show g + 1 + i = g + (i + 1) by ring]
  have := hFs N
  rw [hshift g0] at this
  omega

lemma frogs (N : ℕ) (hN : N = 2025) (s t : ZMod N) (_hst : s ≠ t) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (u v : ℕ → ℕ) (hu : ∀ i < a, u i = 2 ∨ u i = 3 ∨ u i = 5)
    (hv : ∀ i < b, v i = 2 ∨ v i = 3 ∨ v i = 5)
    (hA : s + ((∑ k ∈ range a, u k : ℕ) : ZMod N) = s)
    (hB : t + ((∑ k ∈ range b, v k : ℕ) : ZMod N) = t)
    (hone : ∀ p : ZMod N,
      #{i ∈ range a | s + ((∑ k ∈ range (i + 1), u k : ℕ) : ZMod N) = p} +
      #{i ∈ range b | t + ((∑ k ∈ range (i + 1), v k : ℕ) : ZMod N) = p} = 1) :
    ∑ k ∈ range a, u k = N * 2 ∧ ∑ k ∈ range b, v k = N * 2 := by
  classical
  have : NeZero N := ⟨by omega⟩
  let pA : ℕ → ZMod N := fun i => s + ((∑ k ∈ range i, u k : ℕ) : ZMod N)
  let pB : ℕ → ZMod N := fun i => t + ((∑ k ∈ range i, v k : ℕ) : ZMod N)
  let src : Fin a ⊕ Fin b → ZMod N := Sum.elim (fun i => pA i) (fun i => pB i)
  let dst : Fin a ⊕ Fin b → ZMod N := Sum.elim (fun i => pA (i + 1)) (fun i => pB (i + 1))
  let len : Fin a ⊕ Fin b → ℕ := Sum.elim (fun i => u i) (fun i => v i)
  have hcard : a + b = N := by
    have h1 := card_eq_sum_card_fiberwise (s := range a) (t := univ) (f := fun i => pA (i + 1))
      (fun _ _ => mem_coe.mpr (mem_univ _))
    have h2 := card_eq_sum_card_fiberwise (s := range b) (t := univ) (f := fun i => pB (i + 1))
      (fun _ _ => mem_coe.mpr (mem_univ _))
    rw [card_range] at h1 h2
    have h3 : a + b = ∑ _p : ZMod N, 1 := by
      conv_lhs => rw [h1, h2]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun p _ => hone p
    rw [h3, sum_const, card_univ, ZMod.card, smul_eq_mul, mul_one]
  have hT : Fintype.card (Fin a ⊕ Fin b) = Fintype.card (ZMod N) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ZMod.card, hcard]
  have hdsurj : Function.Surjective dst := by
    intro p
    have h := hone p
    by_cases h1 : 0 < #{i ∈ range a | s + ((∑ k ∈ range (i + 1), u k : ℕ) : ZMod N) = p}
    · obtain ⟨i, hi⟩ := card_pos.mp h1
      obtain ⟨hi, e⟩ := mem_filter.mp hi
      exact ⟨Sum.inl ⟨i, mem_range.mp hi⟩, e⟩
    · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 <
        #{i ∈ range b | t + ((∑ k ∈ range (i + 1), v k : ℕ) : ZMod N) = p})
      obtain ⟨hi, e⟩ := mem_filter.mp hi
      exact ⟨Sum.inr ⟨i, mem_range.mp hi⟩, e⟩
  have hdbij := (Fintype.bijective_iff_surjective_and_card dst).mpr ⟨hdsurj, hT⟩
  have hnext : ∀ x, ∃ y, src y = dst x ∧ y.isLeft = x.isLeft := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · by_cases h : i + 1 < a
      · exact ⟨Sum.inl ⟨i + 1, h⟩, rfl, rfl⟩
      · refine ⟨Sum.inl ⟨0, ha⟩, ?_, rfl⟩
        have e : i + 1 = a := by omega
        change pA 0 = pA (i + 1)
        rw [e]
        exact Eq.trans (by simp [pA]) hA.symm
    · by_cases h : i + 1 < b
      · exact ⟨Sum.inr ⟨i + 1, h⟩, rfl, rfl⟩
      · refine ⟨Sum.inr ⟨0, hb⟩, ?_, rfl⟩
        have e : i + 1 = b := by omega
        change pB 0 = pB (i + 1)
        rw [e]
        exact Eq.trans (by simp [pB]) hB.symm
  have hssurj : Function.Surjective src := by
    intro p
    obtain ⟨x, rfl⟩ := hdsurj p
    obtain ⟨y, hy, -⟩ := hnext x
    exact ⟨y, hy⟩
  have hsbij := (Fintype.bijective_iff_surjective_and_card src).mpr ⟨hssurj, hT⟩
  let E := Equiv.ofBijective src hsbij
  have hE : ∀ x, E.symm (src x) = x := fun x => E.symm_apply_apply x
  have hE' : ∀ p, src (E.symm p) = p := fun p => E.apply_symm_apply p
  let D : ZMod N → ℕ := fun p => len (E.symm p)
  let C : ZMod N → Bool := fun p => (E.symm p).isLeft
  have hlen : ∀ x, dst x = src x + (len x : ZMod N) := by
    rintro (i | i)
    · change s + ((∑ k ∈ range (i + 1), u k : ℕ) : ZMod N) =
        s + ((∑ k ∈ range i, u k : ℕ) : ZMod N) + (u i : ZMod N)
      rw [sum_range_succ, Nat.cast_add, add_assoc]
    · change t + ((∑ k ∈ range (i + 1), v k : ℕ) : ZMod N) =
        t + ((∑ k ∈ range i, v k : ℕ) : ZMod N) + (v i : ZMod N)
      rw [sum_range_succ, Nat.cast_add, add_assoc]
  have hpD : ∀ p, p + (D p : ZMod N) = dst (E.symm p) := fun p => by rw [hlen, hE']
  have hD : ∀ p, D p = 2 ∨ D p = 3 ∨ D p = 5 := by
    intro p
    change len (E.symm p) = 2 ∨ len (E.symm p) = 3 ∨ len (E.symm p) = 5
    rcases E.symm p with i | i
    · exact hu i i.2
    · exact hv i i.2
  have hC : ∀ p, C (p + (D p : ZMod N)) = C p := by
    intro p
    obtain ⟨y, h1, h2⟩ := hnext (E.symm p)
    change (E.symm (p + (D p : ZMod N))).isLeft = (E.symm p).isLeft
    rw [hpD, ← h1, hE, h2]
  have hcast : ∀ i : ℕ, ((i + N : ℕ) : ZMod N) = (i : ZMod N) := fun i => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have hinj : ∀ i j : ℕ, i + D (i : ZMod N) = j + D (j : ZMod N) → i = j := by
    intro i j h
    have h1 : ((i : ZMod N)) = (j : ZMod N) := by
      apply E.symm.injective
      apply hdbij.1
      rw [← hpD, ← hpD, ← Nat.cast_add, ← Nat.cast_add, h]
    rw [h1] at h
    omega
  have hsurj : ∀ j, 5 ≤ j → ∃ i : ℕ, i + D (i : ZMod N) = j := by
    intro j hj
    obtain ⟨x, hx⟩ := hdsurj (j : ZMod N)
    have h1 : D (src x) = len x := by change len (E.symm (src x)) = _; rw [hE]
    have h2 := hD (src x)
    have h3 : ((j - D (src x) : ℕ) : ZMod N) = src x := by
      rw [Nat.cast_sub (by omega), ← hx, hlen, h1, add_sub_cancel_right]
    exact ⟨j - D (src x), by rw [h3]; omega⟩
  -- a function that does not change along the jumps is constant on each route
  have htr : ∀ Q : ZMod N → Bool, (∀ p, Q (p + (D p : ZMod N)) = Q p) →
      ∀ p q, C p = C q → Q p = Q q := by
    intro Q hQ
    have hx : ∀ x, Q (dst x) = Q (src x) := fun x => by
      have := hQ (src x)
      rwa [hpD, hE] at this
    have h1 : ∀ i (hi : i < a), Q (pA i) = Q (pA 0) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih => intro hi; rw [← ih (by omega)]; exact hx (Sum.inl ⟨i, by omega⟩)
    have h2 : ∀ i (hi : i < b), Q (pB i) = Q (pB 0) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih => intro hi; rw [← ih (by omega)]; exact hx (Sum.inr ⟨i, by omega⟩)
    intro p q hpq
    obtain ⟨x, rfl⟩ := hssurj p
    obtain ⟨y, rfl⟩ := hssurj q
    change (E.symm (src x)).isLeft = (E.symm (src y)).isLeft at hpq
    rw [hE, hE] at hpq
    rcases x with i | i <;> rcases y with j | j
    · exact (h1 i i.2).trans (h1 j j.2).symm
    · exact absurd hpq (by simp)
    · exact absurd hpq (by simp)
    · exact (h2 i i.2).trans (h2 j j.2).symm
  have htrans : ∀ (c : ZMod N → Bool), (∀ p q, c p = c q → C p = C q) →
      ∀ g (Q : ℕ → Bool), (∀ i, g ≤ i → Q (i + N) = Q i) →
      (∀ i, g ≤ i → Q (i + D (i : ZMod N)) = Q i) →
      ∀ i j : ℕ, g ≤ i → g ≤ j → c (i : ZMod N) = c (j : ZMod N) → Q i = Q j := by
    intro c hc g Q h1 h2
    have h3 : ∀ m i, g ≤ i → Q (i + N * m) = Q i := by
      intro m i hi
      induction m with
      | zero => rfl
      | succ m ih => rw [← ih, ← h1 (i + N * m) (by omega)]; congr 1; ring
    have hNg : g ≤ N * g := Nat.le_mul_of_pos_left g (by omega)
    let Q' : ZMod N → Bool := fun p => Q (p.val + N * g)
    have h4 : ∀ i : ℕ, g ≤ i → Q' (i : ZMod N) = Q i := by
      intro i hi
      change Q ((i : ZMod N).val + N * g) = Q i
      rw [ZMod.val_natCast, ← h3 (i / N) (i % N + N * g) (by omega), ← h3 g i hi]
      congr 1
      have := Nat.mod_add_div i N
      omega
    intro i j hi hj hij
    rw [← h4 i hi, ← h4 j hj]
    refine htr Q' (fun p => ?_) _ _ (hc _ _ hij)
    have e : ((p.val + N * g : ℕ) : ZMod N) = p := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    have h5 := h2 (p.val + N * g) (by omega)
    rw [e] at h5
    change _ = Q (p.val + N * g)
    rw [← h5, ← h4 _ (by omega), Nat.cast_add, e]
  have hreach : ∀ x : Fin a ⊕ Fin b, ∃ i : ℕ, C (i : ZMod N) = x.isLeft := fun x : Fin a ⊕ Fin b => ⟨(src x).val, by
    rw [ZMod.natCast_zmod_val]; change (E.symm (src x)).isLeft = _; rw [hE]⟩
  have r1 := core N hN (fun i => D (i : ZMod N)) (fun i => C (i : ZMod N)) (fun i => hD _) hinj hsurj
    (fun i => by beta_reduce; rw [hcast]) (fun i => by beta_reduce; rw [hcast])
    (fun i => by beta_reduce; rw [Nat.cast_add]; exact hC _)
    (hreach (Sum.inl ⟨0, ha⟩)) (hreach (Sum.inr ⟨0, hb⟩)) (htrans C fun _ _ h => h)
  have r2 := core N hN (fun i => D (i : ZMod N)) (fun i => !C (i : ZMod N)) (fun i => hD _) hinj hsurj
    (fun i => by beta_reduce; rw [hcast]) (fun i => by beta_reduce; rw [hcast])
    (fun i => by rw [Nat.cast_add, hC])
    ((hreach (Sum.inr ⟨0, hb⟩)).imp fun i h => by beta_reduce; rw [h]; rfl)
    ((hreach (Sum.inl ⟨0, ha⟩)).imp fun i h => by beta_reduce; rw [h]; rfl)
    (htrans (fun p => !C p) fun _ _ h => by simpa using h)
  have hsum : ∀ f : ZMod N → ℕ, ∑ i ∈ range N, f (i : ZMod N) = ∑ x, f (src x) := by
    intro f
    rw [hsbij.sum_comp f]
    refine sum_bij' (fun i _ => (i : ZMod N)) (fun p _ => p.val) (fun _ _ => mem_univ _)
      (fun p _ => mem_range.mpr (ZMod.val_lt p)) (fun i hi => ?_) (fun p _ => ?_) (fun _ _ => rfl)
    · exact ZMod.val_cast_of_lt (mem_range.mp hi)
    · exact ZMod.natCast_zmod_val p
  have r1' := (hsum fun p => if C p then D p else 0).symm.trans r1
  have r2' := (hsum fun p => if (!C p) then D p else 0).symm.trans r2
  have e1 : ∀ x, C (src x) = x.isLeft := fun x => by change (E.symm (src x)).isLeft = _; rw [hE]
  have e2 : ∀ x, D (src x) = len x := fun x => by change len (E.symm (src x)) = _; rw [hE]
  simp only [e1, e2, Fintype.sum_sum_type, Sum.isLeft_inl, Sum.isLeft_inr, len, Sum.elim_inl,
    Sum.elim_inr, ite_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
    sum_const_zero, add_zero, zero_add] at r1' r2'
  exact ⟨(Fin.sum_univ_eq_sum_range u a).symm.trans r1', (Fin.sum_univ_eq_sum_range v b).symm.trans r2'⟩

/-! ### The situation of the problem does occur -/

def jumpsA : List ℕ := (List.replicate 253 [5, 3]).flatten ++ [2, 3] ++ (List.replicate 252 [5, 3]).flatten ++ [5]
def jumpsB : List ℕ := (List.replicate 252 [5, 3]).flatten ++ [5, 5] ++ (List.replicate 253 [3, 5]).flatten

def lands (N : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | s, x :: l => (s + x) % N :: lands N ((s + x) % N) l

lemma lands_count (N : ℕ) (q : ZMod N) (n : ℕ) (hq : (n : ZMod N) = q) (hn : n < N) :
    ∀ (L : List ℕ) (s : ℕ), #{i ∈ range L.length |
      (s : ZMod N) + ((∑ k ∈ range (i + 1), L.getD k 0 : ℕ) : ZMod N) = q} = (lands N s L).count n
  | [], _ => rfl
  | x :: L, s => by
    have h1 : ((((s + x) % N : ℕ)) : ZMod N) = (s : ZMod N) + (x : ZMod N) := by
      rw [ZMod.natCast_mod, Nat.cast_add]
    rw [lands, List.count_cons, ← lands_count N q n hq hn L, card_filter, List.length_cons,
      sum_range_succ', card_filter]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [sum_range_succ' _ (i + 1), h1]
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.cast_add]
      congr 1
      rw [eq_iff_iff, add_comm _ (x : ZMod N), ← add_assoc]
    · rw [zero_add, sum_range_one, List.getD_cons_zero, ← h1, ← hq]
      have h2 : (((s + x) % N : ℕ) : ZMod N) = (n : ZMod N) ↔ ((s + x) % N == n) = true := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_eq_of_lt hn, beq_iff_eq]
      simp only [h2]

/-- Collect the numbers of a list as bits; 0 if some number comes twice. -/
def bitsOf : ℕ → List ℕ → ℕ
  | m, [] => m
  | m, x :: l => if m.testBit x then 0 else bitsOf (m ||| 2 ^ x) l

lemma bitsOf_count (n : ℕ) : ∀ (l : List ℕ) (m : ℕ), bitsOf m l ≠ 0 →
    (if (bitsOf m l).testBit n then 1 else 0) = (if m.testBit n then 1 else 0) + l.count n
  | [], m, _ => rfl
  | x :: l, m, h => by
    rw [bitsOf] at h ⊢
    by_cases h1 : m.testBit x = true
    · rw [ite_eq_left h1] at h; exact absurd rfl h
    · rw [ite_eq_right h1] at h ⊢
      rw [bitsOf_count n l _ h, List.count_cons, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases h2 : x = n
      · subst h2
        simp [h1, add_comm]
      · simp [h2]

lemma bits_check : bitsOf 0 (lands 2025 0 jumpsA ++ lands 2025 2 jumpsB) = 2 ^ 2025 - 1 := by decide +kernel

lemma example_check (n : ℕ) (hn : n < 2025) :
    (lands 2025 0 jumpsA).count n + (lands 2025 2 jumpsB).count n = 1 := by
  have h := bitsOf_count n (lands 2025 0 jumpsA ++ lands 2025 2 jumpsB) 0
  rw [bits_check] at h
  have h1 := h (Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow (by norm_num)))
  rw [Nat.testBit_two_pow_sub_one, Nat.zero_testBit, List.count_append] at h1
  simpa [hn] using h1.symm

lemma example_gen (N : ℕ) (hN : N = 2025) : ∃ (s t : ZMod N) (a b : ℕ) (u v : ℕ → ℕ), s ≠ t ∧ 0 < a ∧ 0 < b ∧
    (∀ i < a, u i = 2 ∨ u i = 3 ∨ u i = 5) ∧ (∀ i < b, v i = 2 ∨ v i = 3 ∨ v i = 5) ∧
    s + ((∑ k ∈ range a, u k : ℕ) : ZMod N) = s ∧ t + ((∑ k ∈ range b, v k : ℕ) : ZMod N) = t ∧
    ∀ p : ZMod N, #{i ∈ range a | s + ((∑ k ∈ range (i + 1), u k : ℕ) : ZMod N) = p} +
      #{i ∈ range b | t + ((∑ k ∈ range (i + 1), v k : ℕ) : ZMod N) = p} = 1 := by
  have : NeZero N := ⟨by omega⟩
  have hsum : ∀ L : List ℕ, ∑ k ∈ range L.length, L.getD k 0 = L.sum := by
    intro L
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [List.length_cons, sum_range_succ', List.sum_cons, ← ih, add_comm]
      rfl
  have hall : ∀ L : List ℕ, (∀ x ∈ L, x = 2 ∨ x = 3 ∨ x = 5) → ∀ i < L.length,
      L.getD i 0 = 2 ∨ L.getD i 0 = 3 ∨ L.getD i 0 = 5 := by
    intro L h i hi
    rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  have hc : ((4050 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ⟨2, by omega⟩
  have sA : jumpsA.sum = 4050 := by decide +kernel
  have sB : jumpsB.sum = 4050 := by decide +kernel
  refine ⟨((0 : ℕ) : ZMod N), ((2 : ℕ) : ZMod N), jumpsA.length, jumpsB.length,
    fun k => jumpsA.getD k 0, fun k => jumpsB.getD k 0, ?_, by decide +kernel, by decide +kernel,
    hall _ (by decide +kernel), hall _ (by decide +kernel), ?_, ?_, fun p => ?_⟩
  · rw [ne_eq, ZMod.natCast_eq_natCast_iff', Nat.zero_mod, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [hsum, sA, hc, add_zero]
  · rw [hsum, sB, hc, add_zero]
  · have hp := ZMod.val_lt p
    rw [lands_count N p p.val (ZMod.natCast_zmod_val p) hp, lands_count N p p.val (ZMod.natCast_zmod_val p) hp]
    have := example_check p.val (by omega)
    rw [← hN] at this
    exact this

/-- The hypotheses of `tst2025_p5` are satisfiable: here is such a pair of frogs. -/
theorem tst2025_p5_example : ∃ (s t : ZMod 2025) (a b : ℕ) (u v : ℕ → ℕ), s ≠ t ∧ 0 < a ∧ 0 < b ∧
    (∀ i < a, u i = 2 ∨ u i = 3 ∨ u i = 5) ∧ (∀ i < b, v i = 2 ∨ v i = 3 ∨ v i = 5) ∧
    s + ((∑ k ∈ range a, u k : ℕ) : ZMod 2025) = s ∧ t + ((∑ k ∈ range b, v k : ℕ) : ZMod 2025) = t ∧
    ∀ p : ZMod 2025, #{i ∈ range a | s + ((∑ k ∈ range (i + 1), u k : ℕ) : ZMod 2025) = p} +
      #{i ∈ range b | t + ((∑ k ∈ range (i + 1), v k : ℕ) : ZMod 2025) = p} = 1 :=
  example_gen 2025 rfl

/-- USA TST 2025 Problem 5. The lily pads are the residues modulo 2025, clockwise. Alice starts on
pad s and makes a jumps of lengths u 0, …, u (a-1); Bob starts on pad t ≠ s and makes b jumps of
lengths v 0, …, v (b-1). All lengths are 2, 3 or 5, both frogs end where they started, and every pad
is the destination of exactly one jump (of Alice or Bob). Then each of them travels exactly 4050
positions, which is two laps.
Reading: each frog makes at least one jump. (Without this the claim is false: Bob alone could visit
all the pads by jumps of 2.) -/
theorem tst2025_p5 (s t : ZMod 2025) (_hst : s ≠ t) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (u v : ℕ → ℕ) (hu : ∀ i < a, u i = 2 ∨ u i = 3 ∨ u i = 5)
    (hv : ∀ i < b, v i = 2 ∨ v i = 3 ∨ v i = 5)
    (hA : s + ((∑ k ∈ range a, u k : ℕ) : ZMod 2025) = s)
    (hB : t + ((∑ k ∈ range b, v k : ℕ) : ZMod 2025) = t)
    (hone : ∀ p : ZMod 2025,
      #{i ∈ range a | s + ((∑ k ∈ range (i + 1), u k : ℕ) : ZMod 2025) = p} +
      #{i ∈ range b | t + ((∑ k ∈ range (i + 1), v k : ℕ) : ZMod 2025) = p} = 1) :
    ∑ k ∈ range a, u k = 4050 ∧ ∑ k ∈ range b, v k = 4050 :=
  frogs 2025 rfl s t _hst a b ha hb u v hu hv hA hB hone

#print axioms tst2025_p5
