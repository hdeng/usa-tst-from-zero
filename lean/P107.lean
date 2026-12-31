import Mathlib

/-- Two-block numbers are xored block by block. -/
lemma xor_blocks (n p q u v : ℕ) (hu : u < 2 ^ n) (hv : v < 2 ^ n) :
    (2 ^ n * p + u) ^^^ (2 ^ n * q + v) = 2 ^ n * (p ^^^ q) + (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hu, Nat.testBit_two_pow_mul_add _ hv,
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hu hv)]
  split_ifs <;> simp [Nat.testBit_xor]

lemma one_xor_odd (m : ℕ) : 1 ^^^ (2 * m + 1) = 2 * m := by
  have := xor_blocks 1 0 m 1 1 (by norm_num) (by norm_num)
  simpa using this

/-- All ones xor (all ones minus c) gives back c. -/
lemma ones_xor (n c : ℕ) (hc : c < 2 ^ n) : (2 ^ n - 1) ^^^ (2 ^ n - (c + 1)) = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_succ hc]
  by_cases h : i < n
  · simp [h]
  · have : c.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [h, this]

/-- Even multiplier: equal outputs force equal lowest digits, one digit at a time. -/
lemma even_inj (r x y : ℕ) (h : x ^^^ (2 * r * x) = y ^^^ (2 * r * y)) : x = y := by
  have key : ∀ k, x % 2 ^ k = y % 2 ^ k := by
    intro k
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      have hm : (2 * r * x) % 2 ^ (k + 1) = (2 * r * y) % 2 ^ (k + 1) := by
        have h1 : (r * x) % 2 ^ k = (r * y) % 2 ^ k := Nat.ModEq.mul_left r ih
        rw [pow_succ', mul_assoc, mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h1]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i < k + 1
      · have a1 := congrArg (fun z => z.testBit i) h
        have a2 := congrArg (fun z => z.testBit i) hm
        simp only [Nat.testBit_xor] at a1
        simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at a2
        rw [a2] at a1
        simp only [hi, decide_true, Bool.true_and]
        revert a1
        cases x.testBit i <;> cases y.testBit i <;> cases (2 * r * y).testBit i <;> simp
      · simp [hi]
  have hx : x < 2 ^ (x + y) := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := x + y))
  have hy : y < 2 ^ (x + y) := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := x + y))
  have := key (x + y)
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- Odd multiplier: the inputs just above and just below a large power of two collide. -/
lemma odd_collide (m n : ℕ) (hn : 2 * m + 1 < 2 ^ n) :
    (2 ^ n + 1) ^^^ ((2 * m + 1) * (2 ^ n + 1))
      = (2 ^ n - 1) ^^^ ((2 * m + 1) * (2 ^ n - 1)) := by
  have h1 : (2 ^ n + 1) ^^^ ((2 * m + 1) * (2 ^ n + 1)) = 2 ^ n * (2 * m) + 2 * m := by
    have := xor_blocks n 1 (2 * m + 1) 1 (2 * m + 1) (by omega) hn
    rw [one_xor_odd] at this
    rw [← this]; congr 1 <;> ring
  have h2 : (2 ^ n - 1) ^^^ ((2 * m + 1) * (2 ^ n - 1)) = 2 ^ n * (2 * m) + 2 * m := by
    have := xor_blocks n 0 (2 * m) (2 ^ n - 1) (2 ^ n - (2 * m + 1)) (by omega) (by omega)
    rw [ones_xor n (2 * m) (by omega)] at this
    simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_xor] at this
    rw [← this]; congr 1
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hn
    rw [hd]
    have e1 : 2 * m + 1 + d + 1 - 1 = 2 * m + 1 + d := by omega
    have e2 : 2 * m + 1 + d + 1 - (2 * m + 1) = d + 1 := by omega
    rw [e1, e2]; ring
  rw [h1, h2]

/-- USA TST 2023 Problem 4. For positive a, the values x xor a*x never repeat
on the natural numbers exactly when a is even. -/
theorem tst2023_p4 (a : ℕ) (_ha : 0 < a) :
    (∀ x y : ℕ, y < x → x ^^^ (a * x) ≠ y ^^^ (a * y)) ↔ Even a := by
  constructor
  · intro H
    by_contra ho
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp ho
    have hn : 2 * m + 1 < 2 ^ (2 * m + 1) := Nat.lt_two_pow_self
    exact H _ _ (by omega) (odd_collide m (2 * m + 1) hn)
  · rintro ⟨r, rfl⟩ x y hxy h
    rw [← two_mul] at h
    exact absurd (even_inj r x y h) (by omega)

#print axioms tst2023_p4
