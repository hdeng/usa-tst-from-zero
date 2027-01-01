import Mathlib

open Finset

/-- Sum of all distances in a sorted list (every pair counted twice) through the running totals. -/
lemma sum_dist (a : ℕ → ℝ) (n : ℕ) (ha : ∀ i j, i ≤ j → j < n → a i ≤ a j) :
    ∑ i ∈ range n, ∑ j ∈ range n, |a i - a j|
      = 2 * (((n : ℝ) - 1) * ∑ i ∈ range n, a i - 2 * ∑ k ∈ range n, ∑ i ∈ range k, a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ i ∈ range n, |a i - a n| = n * a n - ∑ i ∈ range n, a i := by
      rw [sum_congr rfl (g := fun i => a n - a i)]
      · rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      · intro i hi
        have := ha i n (mem_range.1 hi).le (Nat.lt_succ_self n)
        rw [abs_of_nonpos (by linarith)]; ring
    have h2 : ∑ j ∈ range n, |a n - a j| = n * a n - ∑ i ∈ range n, a i := by
      rw [← h1]; exact sum_congr rfl fun i _ => abs_sub_comm _ _
    rw [sum_range_succ, sum_congr rfl fun i _ => sum_range_succ (fun j => |a i - a j|) n,
      sum_add_distrib, sum_range_succ (fun j => |a n - a j|), ih fun i j hij hj => ha i j hij (by omega),
      h1, h2, sum_range_succ a, sum_range_succ (fun k => ∑ i ∈ range k, a i), sub_self, abs_zero]
    push_cast; ring

/-- Lists with the same number of pairs for every difference have the same sum of distances. -/
lemma sum_abs_eq (s : Finset (ℕ × ℕ)) (u v : ℕ × ℕ → ℝ)
    (h : ∀ m : ℝ, (s.filter fun p => u p = m).card = (s.filter fun p => v p = m).card) :
    ∑ p ∈ s, |u p| = ∑ p ∈ s, |v p| := by
  classical
  have h1 : s.val.map u = s.val.map v := by
    ext m
    rw [Multiset.count_map, Multiset.count_map]
    have := h m
    simp only [card_def, filter_val] at this
    simpa only [eq_comm] using this
  have h2 := congrArg (fun t : Multiset ℝ => (t.map fun x => |x|).sum) h1
  rw [Multiset.map_map, Multiset.map_map] at h2
  exact h2

/-- USA TST 2007 Problem 2. Let `a_1 ≤ ... ≤ a_n` and `b_1 ≤ ... ≤ b_n` be real numbers with
`a_1 + ... + a_i ≤ b_1 + ... + b_i` for `i = 1, ..., n - 1` and equal totals. If for every real `m`
the number of pairs `(i, j)` with `a_i - a_j = m` equals the number of pairs `(k, l)` with
`b_k - b_l = m`, then `a_i = b_i` for `i = 1, ..., n`. (Pairs are ordered pairs of indices from
`1, ..., n`, and `i = j` is allowed. Excluding `i = j` changes both counts by `n` at `m = 0` only, so
it gives the same condition. The lists are functions on the natural numbers of which only the values
at `1, ..., n` are used.) -/
theorem tst2007_p2 (n : ℕ) (hn : 0 < n) (a b : ℕ → ℝ)
    (ha : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → a i ≤ a j)
    (hb : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → b i ≤ b j)
    (hle : ∀ i, 1 ≤ i → i ≤ n - 1 → ∑ j ∈ Icc 1 i, a j ≤ ∑ j ∈ Icc 1 i, b j)
    (htot : ∑ j ∈ Icc 1 n, a j = ∑ j ∈ Icc 1 n, b j)
    (hpairs : ∀ m : ℝ, ((Icc 1 n ×ˢ Icc 1 n).filter fun p : ℕ × ℕ => a p.1 - a p.2 = m).card
      = ((Icc 1 n ×ˢ Icc 1 n).filter fun p : ℕ × ℕ => b p.1 - b p.2 = m).card) :
    ∀ i, 1 ≤ i → i ≤ n → a i = b i := by
  have hshift : ∀ (c : ℕ → ℝ) (k : ℕ), ∑ j ∈ Icc 1 k, c j = ∑ j ∈ range k, c (j + 1) := by
    intro c k
    rw [range_eq_Ico, sum_Ico_add' c 0 k 1]; rfl
  have h1 := sum_abs_eq _ (fun p => a p.1 - a p.2) (fun p => b p.1 - b p.2) hpairs
  rw [sum_product, sum_product, hshift, hshift] at h1
  simp only [hshift] at h1 hle htot
  rw [sum_dist (fun i => a (i + 1)) n fun i j hij hj => ha _ _ (by omega) (by omega) (by omega),
    sum_dist (fun i => b (i + 1)) n fun i j hij hj => hb _ _ (by omega) (by omega) (by omega), htot] at h1
  have h2 : ∑ k ∈ range n, ∑ i ∈ range k, a (i + 1) = ∑ k ∈ range n, ∑ i ∈ range k, b (i + 1) := by
    linarith
  have h3 : ∀ k ∈ range n, ∑ i ∈ range k, a (i + 1) ≤ ∑ i ∈ range k, b (i + 1) := by
    intro k hk
    have := mem_range.1 hk
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · simp
    · exact hle k h0 (by omega)
  have h4 := (sum_eq_sum_iff_of_le h3).1 h2
  have h5 : ∀ k ≤ n, ∑ i ∈ range k, a (i + 1) = ∑ i ∈ range k, b (i + 1) := by
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with h | h
    · exact h4 k (mem_range.2 h)
    · rw [h, htot]
  intro i hi hin
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have h6 := h5 (k + 1) hin
  rw [sum_range_succ, sum_range_succ, h5 k (by omega)] at h6
  linarith

#print axioms tst2007_p2
