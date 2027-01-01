import Mathlib

open Finset

/-- `b_1, b_2, ...` are binary digits of `√3 = 1.b_1 b_2 b_3 ...`: every `b_k` with `k ≥ 1` is `0` or
`1`, and `√3 - 1` is the sum of the series `b_1/2 + b_2/4 + b_3/8 + ...`. -/
def IsBinarySqrtThree (b : ℕ → ℕ) : Prop :=
  (∀ k, 1 ≤ k → b k = 0 ∨ b k = 1) ∧ HasSum (fun k : ℕ => (b (k + 1) : ℝ) / 2 ^ (k + 1)) (√3 - 1)

/-- Such digits exist, so the theorem below is not empty. -/
theorem exists_binary : ∃ b, IsBinarySqrtThree b := by
  have h1 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have h2 : √3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 := Real.hasSum_ofDigitsTerm_digits (√3 - 1) (b := 2) (by norm_num) ⟨by linarith, by linarith⟩
  refine ⟨fun k => (Real.digits (√3 - 1) 2 (k - 1) : ℕ), fun k _ => ?_, ?_⟩
  · have := (Real.digits (√3 - 1) 2 (k - 1)).isLt
    simp only; omega
  · convert h3 using 2 with k
    simp only [Nat.add_sub_cancel, Real.ofDigitsTerm, div_eq_mul_inv, Nat.cast_ofNat]

/-- The first `N` digits make a fraction with denominator `2^N`. -/
lemma cut (b : ℕ → ℕ) (N : ℕ) : ∃ A : ℕ, ∑ k ∈ range N, (b (k + 1) : ℝ) / 2 ^ (k + 1) = A / 2 ^ N := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨A, hA⟩ := ih
    refine ⟨2 * A + b (N + 1), ?_⟩
    rw [sum_range_succ, hA]
    push_cast
    field_simp
    ring

/-- USA TST 2016 Problem 4. Let `√3 = 1.b_1 b_2 b_3 ...` in binary. For any positive integer `n` at
least one of the digits `b_n, b_(n+1), ..., b_(2n)` equals `1`. (`b` is any sequence of digits that
represents `√3`. As `√3` is irrational there is only one, and one exists by `exists_binary`; the value
`b 0` is not used.) -/
theorem tst2016_p4 (b : ℕ → ℕ) (hb : IsBinarySqrtThree b) (n : ℕ) (hn : 0 < n) :
    ∃ i, n ≤ i ∧ i ≤ 2 * n ∧ b i = 1 := by
  obtain ⟨h01, hs⟩ := hb
  by_contra hno
  push Not at hno
  have hz : ∀ i, n ≤ i → i ≤ 2 * n → b i = 0 := by
    intro i h1 h2
    rcases h01 i (by omega) with h | h
    · exact h
    · exact absurd h (hno i h1 h2)
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨A, hA⟩ := cut b N
  have hcut : ∑ k ∈ range (2 * (N + 1)), (b (k + 1) : ℝ) / 2 ^ (k + 1) = A / 2 ^ N := by
    rw [← hA]
    symm
    apply sum_subset (range_subset_range.2 (by omega))
    intro k h1 h2
    rw [mem_range] at h1 h2
    rw [hz (k + 1) (by omega) (by omega)]; simp
  -- the part behind digit `2 n`
  have ht := (hasSum_nat_add_iff' (2 * (N + 1))).2 hs
  rw [hcut] at ht
  have hT0 : 0 ≤ √3 - 1 - A / 2 ^ N := ht.nonneg fun k => by positivity
  have hT1 : √3 - 1 - A / 2 ^ N ≤ (1 / 2) ^ (2 * (N + 1) + 1) * 2 := by
    refine hasSum_le (fun k => ?_) ht (hasSum_geometric_two.mul_left _)
    rw [← pow_add, one_div_pow, show 2 * (N + 1) + 1 + k = k + 2 * (N + 1) + 1 by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rcases h01 (k + 2 * (N + 1) + 1) (by omega) with h | h <;> rw [h] <;> norm_num
  -- `q = 2^N`, `a = q + A`
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 ^ N := ⟨_, rfl⟩
  have hqR : (2 : ℝ) ^ N = q := by rw [hq]; push_cast; rfl
  have hq0 : 0 < q := hq ▸ by positivity
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hT2 : ((1 : ℝ) / 2) ^ (2 * (N + 1) + 1) * 2 = 1 / (4 * q ^ 2) := by
    rw [← hqR, one_div_pow]; field_simp; ring
  rw [hT2, hqR] at hT1
  rw [hqR] at hT0
  obtain ⟨T, hT⟩ : ∃ T, T = √3 - 1 - A / q := ⟨_, rfl⟩
  rw [← hT] at hT0 hT1
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx0 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hx2 : √3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have ha : ((q + A : ℕ) : ℝ) = q * √3 - q * T := by
    rw [hT]; push_cast; field_simp; ring
  have hqT : q ^ 2 * T ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hT1 (by positivity : (0 : ℝ) ≤ q ^ 2)
    refine this.trans (le_of_eq ?_)
    field_simp
  have hqT0 : 0 ≤ q ^ 2 * T := by positivity
  have hdiff : 3 * (q : ℝ) ^ 2 - ((q + A : ℕ) : ℝ) ^ 2 = q ^ 2 * T * (2 * √3 - T) := by
    rw [ha]; linear_combination (-(q : ℝ) ^ 2) * h3
  have hTle : T ≤ √3 := by
    have : (0 : ℝ) ≤ A / q := by positivity
    rw [hT]; linarith
  have h4 : 0 ≤ 3 * (q : ℝ) ^ 2 - ((q + A : ℕ) : ℝ) ^ 2 := by
    rw [hdiff]; exact mul_nonneg hqT0 (by linarith)
  have h5 : 3 * (q : ℝ) ^ 2 - ((q + A : ℕ) : ℝ) ^ 2 < 1 := by
    rw [hdiff]
    have h6 : q ^ 2 * T * (2 * √3 - T) ≤ 1 / 4 * (2 * √3) :=
      mul_le_mul hqT (by linarith) (by linarith) (by norm_num)
    linarith
  -- a whole number in `[0, 1)` is `0`, and then `√3` is rational
  have h6 : (q + A) ^ 2 ≤ 3 * q ^ 2 := by
    have : ((q + A : ℕ) : ℝ) ^ 2 ≤ 3 * (q : ℝ) ^ 2 := by linarith
    exact_mod_cast this
  have h7 : 3 * q ^ 2 < (q + A) ^ 2 + 1 := by
    have : 3 * (q : ℝ) ^ 2 < ((q + A : ℕ) : ℝ) ^ 2 + 1 := by linarith
    exact_mod_cast this
  have h8 : 3 * (q : ℝ) ^ 2 = ((q + A : ℕ) : ℝ) ^ 2 := by exact_mod_cast (by omega : 3 * q ^ 2 = (q + A) ^ 2)
  have h9 : √3 = ((q + A : ℕ) : ℝ) / q := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    field_simp; linarith
  have hirr : Irrational √3 := by
    have := Nat.Prime.irrational_sqrt Nat.prime_three
    exact_mod_cast this
  apply hirr
  exact ⟨((q + A : ℕ) : ℚ) / q, by rw [h9]; push_cast; rfl⟩

#print axioms tst2016_p4
