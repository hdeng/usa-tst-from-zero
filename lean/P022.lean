import Mathlib

/-- USA TST 2009 Problem 7. The only real solution of the system
`x³ = 3x - 12y + 50`, `y³ = 12y + 3z - 2`, `z³ = 27z + 27x` is `(2, 4, 6)`. -/
theorem tst2009_p7 (x y z : ℝ) :
    (x ^ 3 = 3 * x - 12 * y + 50 ∧ y ^ 3 = 12 * y + 3 * z - 2 ∧ z ^ 3 = 27 * z + 27 * x) ↔
      (x, y, z) = (2, 4, 6) := by
  rw [Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have A : (x - 2) * (x + 1) ^ 2 = -12 * (y - 4) := by linear_combination h1
    have B : (y - 4) * (y + 2) ^ 2 = 3 * (z - 6) := by linear_combination h2
    have C : (z - 6) * (z + 3) ^ 2 = 27 * (x - 2) := by linear_combination h3
    have K : (972 + ((x + 1) * (y + 2) * (z + 3)) ^ 2) * (x - 2) = 0 := by
      linear_combination (y + 2) ^ 2 * (z + 3) ^ 2 * A - 12 * (z + 3) ^ 2 * B - 36 * C
    have hx : x = 2 := by
      rcases mul_eq_zero.1 K with h | h
      · nlinarith [sq_nonneg ((x + 1) * (y + 2) * (z + 3))]
      · linarith
    subst hx
    have hy : y = 4 := by linarith
    subst hy
    exact ⟨rfl, rfl, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

#print axioms tst2009_p7
