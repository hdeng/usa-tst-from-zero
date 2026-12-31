import Mathlib

/-- The descent: the quotient in `x² + y² + 1 = c (xy + x + y)` is `1` or `2`. -/
lemma quotient (N : ℕ) : ∀ x y c : ℤ, 0 ≤ x → 0 ≤ y → x + y ≤ N →
    x ^ 2 + y ^ 2 + 1 = c * (x * y + x + y) → c = 1 ∨ c = 2 := by
  induction N with
  | zero =>
    intro x y c hx hy hN h
    have h1 : x = 0 := by push_cast at hN; omega
    have h2 : y = 0 := by push_cast at hN; omega
    subst h1 h2; norm_num at h
  | succ N ih =>
    -- by symmetry the first number may be taken as the larger one
    have main : ∀ x y c : ℤ, 0 ≤ y → y ≤ x → x + y ≤ (N + 1 : ℕ) →
        x ^ 2 + y ^ 2 + 1 = c * (x * y + x + y) → c = 1 ∨ c = 2 := by
      intro x y c hy hyx hN h
      have hx : 0 ≤ x := le_trans hy hyx
      have hc : 1 ≤ c := by
        by_contra hlt
        have h1 : 0 ≤ x * y + x + y := by positivity
        nlinarith [sq_nonneg x, sq_nonneg y]
      rcases (by omega : y = 0 ∨ y = 1 ∨ 2 ≤ y) with rfl | rfl | hy2
      · have h1 : x ∣ 1 := ⟨c - x, by linear_combination h⟩
        have h2 := Int.le_of_dvd one_pos h1
        rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
        · norm_num at h
        · right; linarith
      · have h1 : 2 * x + 1 ∣ 9 := ⟨4 * c - (2 * x - 1), by linear_combination 4 * h⟩
        have h2 := Int.le_of_dvd (by norm_num) h1
        have h3 : x ≤ 4 := by omega
        interval_cases x <;> omega
      · -- the other root
        have hx0 : 0 < x := by linarith
        set x' := c * (y + 1) - x with hx'
        have hE : x' ^ 2 + y ^ 2 + 1 = c * (x' * y + x' + y) := by
          rw [hx']; linear_combination h
        have hprod : x * x' = y ^ 2 + 1 - c * y := by rw [hx']; linear_combination -h
        have h0 : 0 ≤ x' := by
          by_contra hneg
          have h1 : x' * y + x' + y ≤ -1 := by nlinarith
          nlinarith [sq_nonneg x', sq_nonneg y]
        have hlt : x' < y := by
          by_contra hge
          have h1 : y * y ≤ x * x' := by nlinarith
          nlinarith
        exact ih x' y c h0 hy (by push_cast at hN; linarith) hE
    intro x y c hx hy hN h
    rcases le_total y x with hxy | hxy
    · exact main x y c hy hxy hN h
    · exact main y x c hx hxy (by linarith) (by linear_combination h)

/-- USA TST 2009 Problem 5. The pairs of positive integers `(m, n)` with
`mn - 1 ∣ (n² - n + 1)²` are `(2, 2)` and, for `t = 0, 1, 2, ...`, the pairs
`((t+1)² + 1, t² + 1)` and `(t² + 1, (t+1)² + 1)`. (Divisibility is over the integers, so
`m = n = 1` with `mn - 1 = 0` is not a solution.) -/
theorem tst2009_p5 (m n : ℤ) :
    (0 < m ∧ 0 < n ∧ m * n - 1 ∣ (n ^ 2 - n + 1) ^ 2) ↔
      (m, n) = (2, 2) ∨ ∃ t : ℕ, (m, n) = (((t : ℤ) + 1) ^ 2 + 1, (t : ℤ) ^ 2 + 1) ∨
        (m, n) = ((t : ℤ) ^ 2 + 1, ((t : ℤ) + 1) ^ 2 + 1) := by
  simp only [Prod.mk.injEq]
  -- step 1: the symmetric condition
  have hsymm : m * n - 1 ∣ (n ^ 2 - n + 1) ^ 2 ↔ m * n - 1 ∣ (m + n - 1) ^ 2 := by
    constructor
    · intro h
      have e : (m + n - 1) ^ 2 = m ^ 2 * (n ^ 2 - n + 1) ^ 2
          - (m * n - 1) * ((n - 1) * (m * (n ^ 2 - n + 1) + (m + n - 1))) := by ring
      rw [e]; exact dvd_sub (Dvd.dvd.mul_left h _) (dvd_mul_right _ _)
    · intro h
      have e : (n ^ 2 - n + 1) ^ 2 = n ^ 2 * (m + n - 1) ^ 2
          - (m * n - 1) * (n * (m + n - 1) + (n ^ 2 - n + 1)) := by ring
      rw [e]; exact dvd_sub (Dvd.dvd.mul_left h _) (dvd_mul_right _ _)
  rw [hsymm]
  constructor
  · rintro ⟨hm, hn, k, hk⟩
    obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by ring⟩
    obtain ⟨y, rfl⟩ : ∃ y, n = y + 1 := ⟨n - 1, by ring⟩
    -- step 2
    have hE : x ^ 2 + y ^ 2 + 1 = (k - 2) * (x * y + x + y) := by linear_combination hk
    rcases quotient (x + y).toNat x y (k - 2) (by omega) (by omega) (by omega) hE with hc | hc
    · rw [hc] at hE
      left
      have h1 : (x - y) ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2 = 0 := by linear_combination 2 * hE
      have h2 : (x - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1)]
      have h3 : (y - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1)]
      have h4 := pow_eq_zero_iff two_ne_zero |>.1 h2
      have h5 := pow_eq_zero_iff two_ne_zero |>.1 h3
      constructor <;> linarith
    · rw [hc] at hE
      right
      have h1 : (x - y - 1) ^ 2 = 4 * y := by linear_combination hE
      have h2 : (2 : ℤ) ∣ x - y - 1 :=
        Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * y, by rw [h1]; ring⟩
      obtain ⟨v, hv⟩ := h2
      have hy : y = v ^ 2 := by rw [hv] at h1; linarith
      have hx : x = (v + 1) ^ 2 := by linear_combination hv + hy
      rcases le_or_gt 0 v with h | h
      · refine ⟨v.toNat, Or.inl ?_⟩
        rw [Int.toNat_of_nonneg h]
        exact ⟨by rw [hx], by rw [hy]⟩
      · refine ⟨(-v - 1).toNat, Or.inr ?_⟩
        rw [Int.toNat_of_nonneg (by omega)]
        exact ⟨by rw [hx]; ring, by rw [hy]; ring⟩
  · rintro (⟨rfl, rfl⟩ | ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · norm_num
    · exact ⟨by positivity, by positivity, 4, by ring⟩
    · exact ⟨by positivity, by positivity, 4, by ring⟩

#print axioms tst2009_p5
