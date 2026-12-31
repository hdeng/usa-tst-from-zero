import Mathlib

open Finset

/-- With all inner coefficients equal to `1` the sum telescopes after multiplying by `x + 1`. -/
lemma alt_sum (x : ℝ) (n : ℕ) :
    (x + 1) * ∑ i ∈ range (n + 1), (-1) ^ i * x ^ i = 1 + (-1) ^ n * x ^ (n + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih => rw [sum_range_succ, mul_add, ih]; ring

/-- USA TST 2014 Problem 4. Let `n` be a positive even integer and `c 1, ..., c (n - 1)` real with
`∑ |c i - 1| < 1`. Then `2 xⁿ - c (n-1) xⁿ⁻¹ + c (n-2) xⁿ⁻² - ... - c 1 x + 2` has no real root.
As `n` is even, the coefficient of `xⁱ` is `(-1)ⁱ c i`. -/
theorem tst2014_p4 (n : ℕ) (hn : 0 < n) (heven : Even n) (c : ℕ → ℝ)
    (hc : ∑ i ∈ Finset.Icc 1 (n - 1), |c i - 1| < 1) :
    ¬ ∃ x : ℝ, 2 * x ^ n + ∑ i ∈ Finset.Icc 1 (n - 1), (-1) ^ i * c i * x ^ i + 2 = 0 := by
  rintro ⟨x, hx⟩
  have hc1 : ∀ i ∈ Icc 1 (n - 1), |c i - 1| < 1 := fun i hi =>
    lt_of_le_of_lt (single_le_sum (f := fun i => |c i - 1|) (fun j _ => abs_nonneg _) hi) hc
  rcases le_or_gt x 0 with h0 | h0
  · have h1 : 0 ≤ ∑ i ∈ Icc 1 (n - 1), (-1) ^ i * c i * x ^ i := by
      apply sum_nonneg
      intro i hi
      have h2 := (abs_lt.1 (hc1 i hi)).1
      have h3 : (-1) ^ i * c i * x ^ i = c i * (-x) ^ i := by rw [neg_pow x]; ring
      rw [h3]
      exact mul_nonneg (by linarith) (pow_nonneg (by linarith) i)
    have h4 : 0 ≤ x ^ n := heven.pow_nonneg x
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hx hc hc1
    have hmodd : (-1 : ℝ) ^ (m + 1) = 1 := heven.neg_one_pow
    -- the part with all inner coefficients equal to one
    have hB : 0 < ∑ i ∈ range (m + 1 + 1), (-1 : ℝ) ^ i * x ^ i := by
      have h1 := alt_sum x (m + 1)
      rw [hmodd, one_mul] at h1
      have h2 : 0 < (x + 1) * ∑ i ∈ range (m + 1 + 1), (-1 : ℝ) ^ i * x ^ i := by
        rw [h1]; positivity
      exact (pos_iff_pos_of_mul_pos h2).1 (by linarith)
    have hBs : ∑ i ∈ range (m + 1 + 1), (-1 : ℝ) ^ i * x ^ i
        = 1 + ∑ i ∈ Icc 1 m, (-1 : ℝ) ^ i * x ^ i + x ^ (m + 1) := by
      rw [sum_range_succ, hmodd, one_mul, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
      simp only [pow_zero, mul_one, zero_add]
      rfl
    -- the error
    have hM : ∀ i ∈ Icc 1 m, x ^ i ≤ max 1 (x ^ (m + 1)) := by
      intro i hi
      rcases le_total x 1 with h | h
      · exact le_max_of_le_left (pow_le_one₀ h0.le h)
      · exact le_max_of_le_right (pow_le_pow_right₀ h (by have := (mem_Icc.1 hi).2; omega))
    have hE : |∑ i ∈ Icc 1 m, (-1 : ℝ) ^ i * (c i - 1) * x ^ i| ≤ max 1 (x ^ (m + 1)) := by
      calc _ ≤ ∑ i ∈ Icc 1 m, |(-1 : ℝ) ^ i * (c i - 1) * x ^ i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Icc 1 m, |c i - 1| * max 1 (x ^ (m + 1)) := by
          apply sum_le_sum
          intro i hi
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (pow_pos h0 i)]
          exact mul_le_mul_of_nonneg_left (hM i hi) (abs_nonneg _)
        _ = (∑ i ∈ Icc 1 m, |c i - 1|) * max 1 (x ^ (m + 1)) := by rw [sum_mul]
        _ ≤ 1 * max 1 (x ^ (m + 1)) :=
          mul_le_mul_of_nonneg_right hc.le (le_max_of_le_left zero_le_one)
        _ = _ := one_mul _
    have hMlt : max 1 (x ^ (m + 1)) < x ^ (m + 1) + 1 := by
      have := pow_pos h0 (m + 1)
      exact max_lt (by linarith) (by linarith)
    have hsplit : ∑ i ∈ Icc 1 m, (-1 : ℝ) ^ i * c i * x ^ i
        = ∑ i ∈ Icc 1 m, (-1 : ℝ) ^ i * x ^ i
          + ∑ i ∈ Icc 1 m, (-1 : ℝ) ^ i * (c i - 1) * x ^ i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    have h5 := (abs_le.1 hE).1
    rw [hBs] at hB
    rw [hsplit] at hx
    linarith

#print axioms tst2014_p4
