import Mathlib

/-- The tangent-line bound used for each term. -/
lemma term_bound (x s : ℝ) (hx : 0 < x) (hs : 0 < s) :
    (9 * x - 2 * s) / 27 ≤ x ^ 3 / s ^ 2 := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (3 * x - s)) (by positivity : (0 : ℝ) ≤ 3 * x + 2 * s)]

lemma flip_term (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a * b * c = 1) :
    1 / (a ^ 5 * (b + 2 * c) ^ 2) = (1 / a) ^ 3 / (2 * (1 / b) + 1 / c) ^ 2 := by
  have e : 2 * (1 / b) + 1 / c = a * (b + 2 * c) := by
    have h1 : 1 / b = a * c := by field_simp; linarith
    have h2 : 1 / c = a * b := by field_simp; linarith
    rw [h1, h2]; ring
  rw [e]
  have : 0 < b + 2 * c := by positivity
  field_simp

/-- USA TST 2010 Problem 2. -/
theorem tst2010_p2 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a * b * c = 1) :
    1 / 3 ≤ 1 / (a ^ 5 * (b + 2 * c) ^ 2) + 1 / (b ^ 5 * (c + 2 * a) ^ 2)
      + 1 / (c ^ 5 * (a + 2 * b) ^ 2) := by
  rw [flip_term a b c ha hb hc h, flip_term b c a hb hc ha (by linarith),
    flip_term c a b hc ha hb (by linarith)]
  have hx : 0 < 1 / a := by positivity
  have hy : 0 < 1 / b := by positivity
  have hz : 0 < 1 / c := by positivity
  have hp : (1 / a) * (1 / b) * (1 / c) = 1 := by
    rw [show (1 / a) * (1 / b) * (1 / c) = 1 / (a * b * c) by field_simp, h]; norm_num
  generalize 1 / a = x at *
  generalize 1 / b = y at *
  generalize 1 / c = z at *
  have h1 := term_bound x (2 * y + z) hx (by positivity)
  have h2 := term_bound y (2 * z + x) hy (by positivity)
  have h3 := term_bound z (2 * x + y) hz (by positivity)
  have hs : 3 ≤ x + y + z := by
    by_contra hlt
    push_neg at hlt
    have hc3 : (x + y + z) ^ 3 < 27 := by
      have : (x + y + z) ^ 3 < 3 ^ 3 := by gcongr
      linarith
    nlinarith [mul_nonneg hx.le (sq_nonneg (y - z)), mul_nonneg hy.le (sq_nonneg (z - x)),
      mul_nonneg hz.le (sq_nonneg (x - y)),
      mul_nonneg (by positivity : (0 : ℝ) ≤ x + y + z)
        (by positivity : (0 : ℝ) ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2)]
  linarith

#print axioms tst2010_p2
