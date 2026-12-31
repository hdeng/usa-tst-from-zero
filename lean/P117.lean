import Mathlib

lemma loop_cont (a R : ℝ) : ContinuousOn (fun r : ℝ => 1 / r + r * (a - r)) (Set.Icc 1 R) := by
  intro x hx
  have h0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hx.1)
  have h1 : ContinuousAt (fun r : ℝ => 1 / r) x := by
    simp only [one_div]; exact continuousAt_inv₀ h0
  have h2 : ContinuousAt (fun r : ℝ => r * (a - r)) x := by fun_prop
  exact (h1.add h2).continuousWithinAt

/-- USA TST 2025 Problem 2. Real sequences with `a 1 > b 1`, `a (n+1) = a n ^ 2 - 2 b n` and
`b (n+1) = b n ^ 2 - 2 a n` for all positive integers `n`. Then `a` is eventually increasing: there
is a positive integer `N` with `a k < a (k + 1)` for all `k > N`. -/
theorem tst2025_p2 (a b : ℕ → ℝ) (h1 : b 1 < a 1)
    (ha : ∀ n : ℕ, 0 < n → a (n + 1) = a n ^ 2 - 2 * b n)
    (hb : ∀ n : ℕ, 0 < n → b (n + 1) = b n ^ 2 - 2 * a n) :
    ∃ N : ℕ, 0 < N ∧ ∀ k : ℕ, N < k → a k < a (k + 1) := by
  -- step 1: a line through `(r, 1/r)` with slope `r > 1` passes through the starting point
  obtain ⟨r, hr1, hr⟩ : ∃ r : ℝ, 1 < r ∧ 1 / r + r * (a 1 - r) = b 1 := by
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = |a 1| + |b 1| + 2 := ⟨_, rfl⟩
    have p1 := abs_nonneg (a 1)
    have p2 := abs_nonneg (b 1)
    have p3 := le_abs_self (a 1)
    have p4 := neg_abs_le (b 1)
    have hR1 : 1 ≤ R := by linarith
    have hhR : 1 / R + R * (a 1 - R) ≤ b 1 := by
      have e1 : 1 / R ≤ 1 := by rw [div_le_one (by linarith)]; exact hR1
      have e2 : R * (a 1 - R) ≤ -|b 1| - 2 := by
        have e3 : a 1 - R ≤ -|b 1| - 2 := by linarith
        nlinarith
      linarith
    have hh1 : b 1 ≤ 1 / 1 + 1 * (a 1 - 1) := by linarith
    obtain ⟨r, hrI, hrb⟩ := intermediate_value_Icc' hR1 (loop_cont (a 1) R) ⟨hhR, hh1⟩
    simp only at hrb
    refine ⟨r, lt_of_le_of_ne hrI.1 ?_, hrb⟩
    rintro rfl
    linarith
  -- steps 2 to 4: the form is kept, and `r` is squared
  have hform : ∀ n : ℕ, ∃ u : ℝ, a (n + 1) = r ^ 2 ^ n + u ∧
      b (n + 1) = 1 / r ^ 2 ^ n + r ^ 2 ^ n * u := by
    intro n
    induction n with
    | zero => exact ⟨a 1 - r, by simp, by simp only [zero_add, pow_zero, pow_one]; exact hr.symm⟩
    | succ n ih =>
      obtain ⟨u, hu1, hu2⟩ := ih
      have hs : r ^ 2 ^ (n + 1) = (r ^ 2 ^ n) ^ 2 := by rw [← pow_mul, pow_succ]
      have hpos : 0 < r ^ 2 ^ n := by positivity
      refine ⟨u ^ 2 - 2 / r ^ 2 ^ n, ?_, ?_⟩
      · rw [ha (n + 1) (by omega), hu1, hu2, hs]; field_simp; ring
      · rw [hb (n + 1) (by omega), hu1, hu2, hs]; field_simp; ring
  -- step 5: the slopes grow past `2`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 < r ^ N := pow_unbounded_of_one_lt 2 hr1
  refine ⟨N + 1, by omega, fun k hk => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨u, hu1, hu2⟩ := hform n
  have hbig : 2 < r ^ 2 ^ n := by
    refine lt_of_lt_of_le hN (pow_le_pow_right₀ hr1.le ?_)
    have : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  rw [ha (n + 1) (by omega), hu1, hu2]
  generalize r ^ 2 ^ n = s at hbig
  have h2 : 1 / s < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hbig
  nlinarith [sq_nonneg (u - 1 / 2)]

#print axioms tst2025_p2
