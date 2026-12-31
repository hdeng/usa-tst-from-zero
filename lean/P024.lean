import Mathlib

/-- USA TST 2009 Problem 9. For positive reals `x, y, z`,
`x³(y²+z²)² + y³(z²+x²)² + z³(x²+y²)² ≥ xyz(xy(x+y)² + yz(y+z)² + zx(z+x)²)`. -/
theorem tst2009_p9 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x * y * z * (x * y * (x + y) ^ 2 + y * z * (y + z) ^ 2 + z * x * (z + x) ^ 2) ≤
      x ^ 3 * (y ^ 2 + z ^ 2) ^ 2 + y ^ 3 * (z ^ 2 + x ^ 2) ^ 2 + z ^ 3 * (x ^ 2 + y ^ 2) ^ 2 := by
  -- the three squares of the written proof after the substitution `a = 1/x, b = 1/y, c = 1/z`
  have key : x ^ 3 * (y ^ 2 + z ^ 2) ^ 2 + y ^ 3 * (z ^ 2 + x ^ 2) ^ 2 + z ^ 3 * (x ^ 2 + y ^ 2) ^ 2
      - x * y * z * (x * y * (x + y) ^ 2 + y * z * (y + z) ^ 2 + z * x * (z + x) ^ 2)
      = x * (x * z ^ 2 - y * z ^ 2 - x * y ^ 2 + y ^ 2 * z) ^ 2
        + y * (y * x ^ 2 - z * x ^ 2 - y * z ^ 2 + z ^ 2 * x) ^ 2
        + z * (z * y ^ 2 - x * y ^ 2 - z * x ^ 2 + x ^ 2 * y) ^ 2 := by ring
  have : 0 ≤ x * (x * z ^ 2 - y * z ^ 2 - x * y ^ 2 + y ^ 2 * z) ^ 2
        + y * (y * x ^ 2 - z * x ^ 2 - y * z ^ 2 + z ^ 2 * x) ^ 2
        + z * (z * y ^ 2 - x * y ^ 2 - z * x ^ 2 + x ^ 2 * y) ^ 2 := by positivity
  linarith

#print axioms tst2009_p9
