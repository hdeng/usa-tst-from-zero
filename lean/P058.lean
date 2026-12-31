import Mathlib

/-- USA TST 2013 Problem 8. Yes: there is a polynomial `P` in three variables with integer
coefficients such that a positive integer `n` is not a perfect square if and only if
`P (x, y, z) = n` for some positive integers `x, y, z`. -/
theorem tst2013_p8 : ∃ P : MvPolynomial (Fin 3) ℤ, ∀ n : ℤ, 0 < n →
    ((¬ ∃ s : ℤ, n = s ^ 2) ↔
      ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ MvPolynomial.eval ![x, y, z] P = n) := by
  refine ⟨MvPolynomial.X 0 * (1 - ((MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2) *
    ((MvPolynomial.X 1 + 1) ^ 2 - MvPolynomial.X 0) - MvPolynomial.X 2) ^ 2), fun n hn => ?_⟩
  simp only [map_mul, map_sub, map_one, map_pow, map_add, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · intro hs
    have h0 : 0 ≤ Int.sqrt n := Int.sqrt_nonneg n
    have h1 : Int.sqrt n * Int.sqrt n ≤ n := by
      have := Nat.sqrt_le n.toNat
      have e : Int.sqrt n = (Nat.sqrt n.toNat : ℤ) := rfl
      rw [e]; zify at this; rwa [Int.toNat_of_nonneg hn.le] at this
    have h2 : n < (Int.sqrt n + 1) * (Int.sqrt n + 1) := by
      have := Nat.lt_succ_sqrt n.toNat
      have e : Int.sqrt n = (Nat.sqrt n.toNat : ℤ) := rfl
      rw [e]; zify at this; rwa [Int.toNat_of_nonneg hn.le] at this
    generalize Int.sqrt n = y at h0 h1 h2
    have h3 : y ^ 2 < n := lt_of_le_of_ne (by nlinarith) (fun h => hs ⟨y, h.symm⟩)
    have h4 : 0 < y := by
      rcases h0.lt_or_eq with h | h
      · exact h
      · subst h; exact absurd ⟨1, by linarith⟩ hs
    refine ⟨n, y, (n - y ^ 2) * ((y + 1) ^ 2 - n), hn, h4,
      mul_pos (by linarith) (by nlinarith), by ring⟩
  · rintro ⟨x, y, z, hx, hy, hz, hP⟩ ⟨s, rfl⟩
    set D := (x - y ^ 2) * ((y + 1) ^ 2 - x) - z with hD
    have h1 : 0 < 1 - D ^ 2 := by
      have : 0 < x * (1 - D ^ 2) := by rw [hP]; exact hn
      exact (pos_iff_pos_of_mul_pos this).1 hx
    have hD0 : D = 0 := by
      by_contra hne
      have := Int.one_le_abs hne
      have h2 : 1 ≤ D ^ 2 := by rw [← sq_abs]; nlinarith
      linarith
    rw [hD0] at hP
    have hxs : x = s ^ 2 := by linarith
    subst hxs
    have hA : 0 < (s ^ 2 - y ^ 2) * ((y + 1) ^ 2 - s ^ 2) := by linarith
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hA with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have h5 := sq_lt_sq.1 (by linarith : y ^ 2 < s ^ 2)
      have h6 := sq_lt_sq.1 (by linarith : s ^ 2 < (y + 1) ^ 2)
      rw [abs_of_pos hy] at h5
      rw [abs_of_pos (by linarith : (0 : ℤ) < y + 1)] at h6
      linarith
    · nlinarith

#print axioms tst2013_p8
