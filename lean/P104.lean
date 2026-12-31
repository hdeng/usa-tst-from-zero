import Mathlib

open Finset

/-- The length of a hop between the points at positions p and q of a track with N equally spaced
points at unit distance: the shorter of the two arcs. -/
def hop {N : ℕ} (p q : Fin N) : ℕ := min (max (p : ℕ) q - min (p : ℕ) q) (N - (max (p : ℕ) q - min (p : ℕ) q))

/-- Side of the line j, which joins the midpoint gate after point j to the one after point j + n. -/
def side (n j p : ℕ) : Bool := decide (j < p ∧ p ≤ j + n)

/-- A hop is at most as long as the number of lines it crosses. -/
lemma hop_le (n : ℕ) (p q : Fin (2 * n)) :
    hop p q ≤ #{j ∈ range n | side n j p ≠ side n j q} := by
  wlog h : (p : ℕ) ≤ q generalizing p q
  · have := this q p (by omega)
    have e : hop p q = hop q p := by unfold hop; rw [max_comm, min_comm (p : ℕ)]
    rw [e]
    refine this.trans (le_of_eq ?_)
    congr 1; ext j; simp only [mem_filter, ne_eq, eq_comm]
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  simp only [hop] at h ⊢
  rw [max_eq_right h, min_eq_left h]
  have key : ∀ s : Finset ℕ, (∀ j ∈ s, j < n ∧ side n j p ≠ side n j q) →
      #s ≤ #{j ∈ range n | side n j p ≠ side n j q} := fun s hs =>
    card_le_card fun j hj => by
      rw [mem_filter, mem_range]; exact hs j hj
  have sd : ∀ j, side n j p ≠ side n j q ↔
      ((j < p ∧ p ≤ j + n) ∧ ¬ (j < q ∧ q ≤ j + n)) ∨ (¬ (j < p ∧ p ≤ j + n) ∧ (j < q ∧ q ≤ j + n)) := by
    intro j
    unfold side
    by_cases a : (j < p ∧ p ≤ j + n) <;> by_cases b : (j < q ∧ q ≤ j + n) <;> simp only [a, b] <;> simp
  by_cases c1 : q ≤ n
  · have := key (Ico p q) (by intro j hj; rw [mem_Ico] at hj; rw [sd]; omega)
    rw [Nat.card_Ico] at this
    exact (min_le_left _ _).trans this
  by_cases c2 : n < p
  · have := key (Ico (p - n) (q - n)) (by intro j hj; rw [mem_Ico] at hj; rw [sd]; omega)
    rw [Nat.card_Ico] at this
    exact (min_le_left _ _).trans (by omega)
  by_cases c3 : p ≤ q - n
  · have := key (range p ∪ Ico (q - n) n) (by
      intro j hj; rw [mem_union, mem_range, mem_Ico] at hj; rw [sd]; omega)
    rw [card_union_of_disjoint (by
      rw [disjoint_left]; intro j h1 h2; rw [mem_range] at h1; rw [mem_Ico] at h2; omega),
      card_range, Nat.card_Ico] at this
    exact (min_le_right _ _).trans (by omega)
  · have := key (range (q - n) ∪ Ico p n) (by
      intro j hj; rw [mem_union, mem_range, mem_Ico] at hj; rw [sd]; omega)
    rw [card_union_of_disjoint (by
      rw [disjoint_left]; intro j h1 h2; rw [mem_range] at h1; rw [mem_Ico] at h2; omega),
      card_range, Nat.card_Ico] at this
    exact (min_le_left _ _).trans (by omega)

/-- A quantity that never changes from one stop to the next is the same at all stops. -/
lemma const_of_step {N : ℕ} [NeZero N] {α : Type*} (f : Fin N → α) (h : ∀ i, f (i + 1) = f i) :
    ∀ i, f i = f 0 := by
  have : ∀ k : ℕ, f (Fin.ofNat N k) = f 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, ← h (Fin.ofNat N k)]
      congr 1
      apply Fin.ext
      simp [Fin.val_add]
  intro i
  have h2 := this i
  rwa [show Fin.ofNat N (i : ℕ) = i from Fin.ext (Nat.mod_eq_of_lt i.2)] at h2

/-- The upper bound for 2n points. -/
lemma tour_le (n : ℕ) (hn : 0 < n) [NeZero (2 * n)] (A : Fin (2 * n) ≃ Fin (2 * n)) :
    ∑ i, hop (A i) (A (i + 1)) ≤ (n - 1) * (2 * n - 2) + 2 * n := by
  classical
  let c : ℕ → ℕ := fun j => #{i | side n j (A i) ≠ side n j (A (i + 1))}
  have h1 : ∑ i, hop (A i) (A (i + 1)) ≤ ∑ j ∈ range n, c j := by
    calc _ ≤ ∑ i, #{j ∈ range n | side n j (A i) ≠ side n j (A (i + 1))} :=
          sum_le_sum fun i _ => hop_le n _ _
      _ = _ := by
          simp only [c, card_filter]
          exact sum_comm
  have hle : ∀ j, c j ≤ 2 * n := fun j => (card_le_univ _).trans (by simp)
  -- a closed trip crosses each line an even number of times
  have heven : ∀ j, Even (c j) := by
    intro j
    have hz : ((c j : ℕ) : ZMod 2) = 0 := by
      have e : ∀ a b : Bool, (if a ≠ b then (1 : ZMod 2) else 0)
          = (if a = true then 1 else 0) + (if b = true then 1 else 0) := by decide
      simp only [c, card_filter]
      push_cast
      simp only [e]
      rw [sum_add_distrib]
      have := Equiv.sum_comp (Equiv.addRight (1 : Fin (2 * n)))
        (fun i => if side n j (A i) = true then (1 : ZMod 2) else 0)
      simp only [Equiv.coe_addRight] at this
      exact (congrArg _ this).trans (CharTwo.add_self_eq_zero _)
    exact (ZMod.natCast_eq_zero_iff_even).mp hz
  -- two lines cannot both be crossed by all the hops
  have hone : ∀ j < n, ∀ k < n, j < k → c j = 2 * n → c k = 2 * n → False := by
    intro j hj k hk hjk h2 h3
    have full : ∀ l, c l = 2 * n → ∀ i, side n l (A (i + 1)) = !side n l (A i) := by
      intro l hl i
      have : (univ.filter fun i => side n l (A i) ≠ side n l (A (i + 1))) = univ := by
        apply eq_univ_of_card; rw [Fintype.card_fin]; exact hl
      have hi := mem_univ i
      rw [← this, mem_filter] at hi
      have := hi.2
      revert this
      cases side n l (A i) <;> cases side n l (A (i + 1)) <;> simp
    have cst := const_of_step (fun i => xor (side n j (A i)) (side n k (A i))) (by
      intro i
      simp only [full j h2, full k h3]
      cases side n j (A i) <;> cases side n k (A i) <;> rfl)
    have val : ∀ p : Fin (2 * n), xor (side n j p) (side n k p)
        = xor (side n j (A 0)) (side n k (A 0)) := by
      intro p
      have := cst (A.symm p)
      simpa using this
    have e1 := val ⟨j + 1, by omega⟩
    have e2 := val ⟨k + 1, by omega⟩
    rw [← e2] at e1
    have a1 : side n j (j + 1) = true := by simp [side]; omega
    have a2 : side n k (j + 1) = false := by simp [side]; omega
    have a3 : side n j (k + 1) = true := by simp [side]; omega
    have a4 : side n k (k + 1) = true := by simp [side]; omega
    simp only [a1, a2, a3, a4] at e1
    exact absurd e1 (by decide)
  have hsmall : ∀ j, c j ≠ 2 * n → c j ≤ 2 * n - 2 := by
    intro j h
    obtain ⟨r, hr⟩ := heven j
    have := hle j
    omega
  refine h1.trans ?_
  by_cases hex : ∃ j ∈ range n, c j = 2 * n
  · obtain ⟨j, hj, hcj⟩ := hex
    rw [← sum_erase_add _ _ hj, hcj]
    have : ∑ k ∈ (range n).erase j, c k ≤ #((range n).erase j) * (2 * n - 2) := by
      apply sum_le_card_nsmul
      intro k hk
      rw [mem_erase, mem_range] at hk
      rw [mem_range] at hj
      apply hsmall
      intro hck
      rcases lt_or_gt_of_ne hk.1 with h | h
      · exact hone k hk.2 j hj h hck hcj
      · exact hone j hj k hk.2 h hcj hck
    rw [card_erase_of_mem hj, card_range] at this
    omega
  · push Not at hex
    have : ∑ k ∈ range n, c k ≤ #(range n) * (2 * n - 2) :=
      sum_le_card_nsmul _ _ _ fun k hk => hsmall k (hex k hk)
    rw [card_range] at this
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : 2 * (m + 1) - 2 = 2 * m := by omega
    rw [e] at this ⊢
    simp only [Nat.add_sub_cancel]
    nlinarith

lemma tour_le' (n N : ℕ) (hN : N = 2 * n) (hn : 0 < n) [NeZero N] (A : Fin N ≃ Fin N) :
    ∑ i, hop (A i) (A (i + 1)) ≤ (n - 1) * (2 * n - 2) + 2 * n := by
  subst hN; exact tour_le n hn A

/-- The tour 0, n, 1, n + 1, 2, … for n = 1011. -/
def zig (i : Fin 2022) : Fin 2022 :=
  if h : (i : ℕ) % 2 = 0 then ⟨(i : ℕ) / 2, by omega⟩ else ⟨(i : ℕ) / 2 + 1011, by omega⟩

lemma zig_inj : Function.Injective zig := by
  intro a b h
  unfold zig at h
  apply Fin.ext
  split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> omega

lemma zig_hop (i : Fin 2022) : hop (zig i) (zig (i + 1)) =
    if (i : ℕ) = 2021 then 1 else if (i : ℕ) % 2 = 0 then 1011 else 1010 := by
  by_cases h : (i : ℕ) = 2021
  · have : i = ⟨2021, by norm_num⟩ := Fin.ext h
    subst this; decide +kernel
  · have hv : ((i + 1 : Fin 2022) : ℕ) = i + 1 := by
      rw [Fin.val_add]
      have : ((1 : Fin 2022) : ℕ) = 1 := rfl
      rw [this]
      apply Nat.mod_eq_of_lt; omega
    have hi := i.2
    rw [ite_eq_right h]
    unfold zig hop
    simp only [hv]
    by_cases h2 : (i : ℕ) % 2 = 0
    · have h3 : ¬ ((i : ℕ) + 1) % 2 = 0 := by omega
      simp only [h2, h3, dite_true, dite_false, ite_true]; omega
    · have h3 : ((i : ℕ) + 1) % 2 = 0 := by omega
      simp only [h2, h3, dite_true, dite_false, ite_false]; omega

lemma zig_sum (m : ℕ) (hm : m ≤ 1010) :
    ∑ i ∈ range (2 * m), (if i = 2021 then 1 else if i % 2 = 0 then 1011 else 1010) = 2021 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a : ¬ 2 * m = 2021 := by omega
    have b : ¬ 2 * m + 1 = 2021 := by omega
    have c : 2 * m % 2 = 0 := by omega
    have d : ¬ (2 * m + 1) % 2 = 0 := by omega
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih (by omega)]
    simp only [a, b, c, d, ite_true, ite_false]
    ring

/-- USA TST 2023 Problem 1. The 2022 equally spaced points of a circular track of circumference
2022 are numbered 0, …, 2021 along the track, so neighbors are at arc distance 1. A labeling is a
bijection `A`; the bunny hops from `A i` to `A (i + 1)`, where the last index is followed by the
first (addition in `Fin 2022` is cyclic). Each hop uses the shorter arc (`hop`). The largest
possible total length is 2042222. -/
theorem tst2023_p1 :
    IsGreatest {L : ℕ | ∃ A : Fin 2022 ≃ Fin 2022, L = ∑ i, hop (A i) (A (i + 1))} 2042222 := by
  constructor
  · refine ⟨Equiv.ofBijective zig (Finite.injective_iff_bijective.mp zig_inj), ?_⟩
    simp only [Equiv.ofBijective_apply, zig_hop]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => if i = 2021 then 1 else if i % 2 = 0 then 1011 else 1010) 2022]
    have h := zig_sum 1010 le_rfl
    rw [show 2022 = 2 * 1010 + 1 + 1 by norm_num, sum_range_succ, sum_range_succ, h]
    norm_num
  · intro L hL
    obtain ⟨A, hA⟩ := hL
    rw [hA]
    have h1 := tour_le' 1011 2022 (by norm_num) (by norm_num) A
    have h2 : (1011 - 1) * (2 * 1011 - 2) + 2 * 1011 = 2042222 := by norm_num
    rw [h2] at h1
    exact h1

#print axioms tst2023_p1
