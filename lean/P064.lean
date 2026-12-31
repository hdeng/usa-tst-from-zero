import Mathlib

open Polynomial

/-- Step 2: `u ^ n = 1` and `(1 - u) ^ n = 1` have no common complex solution for `n = 2 ^ k`,
`k ≥ 1`. -/
lemma no_common (k : ℕ) (u : ℂ) (h1 : u ^ 2 ^ (k + 1) = 1) (h2 : (1 - u) ^ 2 ^ (k + 1) = 1) :
    False := by
  have hn : 2 ^ (k + 1) ≠ 0 := by positivity
  have a1 : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one h1 hn]; norm_num
  have a2 : Complex.normSq (1 - u) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one h2 hn]; norm_num
  rw [Complex.normSq_apply] at a1 a2
  simp at a2
  have hre : u.re = 1 / 2 := by nlinarith
  have him : u.im * u.im = 3 / 4 := by rw [hre] at a1; linarith
  have hq : u ^ 2 - u + 1 = 0 := by
    apply Complex.ext
    · simp [pow_two, hre]; linarith
    · simp [pow_two, hre]; ring
  have h3 : u ^ 3 = -1 := by linear_combination (u + 1) * hq
  have h6 : u ^ 6 = 1 := by
    rw [show 6 = 3 * 2 from rfl, pow_mul, h3]; norm_num
  have hmod : ∀ k : ℕ, 2 ^ (k + 1) % 6 = 2 ∨ 2 ^ (k + 1) % 6 = 4 := by
    intro k
    induction k with
    | zero => left; norm_num
    | succ k ih => rw [pow_succ]; omega
  have h7 : u ^ (2 ^ (k + 1) % 6) = 1 := by
    rw [← h1]
    conv_rhs => rw [← Nat.div_add_mod (2 ^ (k + 1)) 6, pow_add, pow_mul, h6, one_pow, one_mul]
  have hu : u = -1 := by
    rcases hmod k with h | h <;> rw [h] at h7
    · linear_combination h3 - u * h7
    · linear_combination u * h3 - h7
  rw [hu] at hq
  norm_num at hq

/-- Clearing denominators. -/
lemma clear (a : ℚ[X]) : ∃ d : ℕ, 0 < d ∧ ∃ A : ℤ[X], A.map (Int.castRingHom ℚ) = C (d : ℚ) * a := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d, hd, A, hA⟩ := hp
    obtain ⟨e, he, B, hB⟩ := hq
    refine ⟨d * e, by positivity, C (e : ℤ) * A + C (d : ℤ) * B, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hA, hB]
    simp; ring
  | monomial n a =>
    refine ⟨a.den, a.den_pos, monomial n a.num, ?_⟩
    rw [map_monomial, C_mul_monomial]
    congr 1
    simp [mul_comm, Rat.mul_den_eq_num]

/-- Step 3. -/
lemma bezout (k : ℕ) : ∃ R : ℕ, 0 < R ∧ ∃ A B : ℤ[X],
    A * (X ^ 2 ^ (k + 1) - 1) + B * ((1 - X) ^ 2 ^ (k + 1) - 1) = C (R : ℤ) := by
  have hc : IsCoprime (X ^ 2 ^ (k + 1) - 1 : ℚ[X]) ((1 - X) ^ 2 ^ (k + 1) - 1) := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
    intro u
    by_contra h
    push Not at h
    simp only [map_sub, map_pow, aeval_X, map_one] at h
    exact no_common k u (sub_eq_zero.1 h.1) (sub_eq_zero.1 h.2)
  obtain ⟨a, b, hab⟩ := hc
  obtain ⟨d, hd, A, hA⟩ := clear a
  obtain ⟨e, he, B, hB⟩ := clear b
  refine ⟨d * e, by positivity, C (e : ℤ) * A, C (d : ℤ) * B, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_one, map_X, map_C, hA, hB]
  have : (C (((d * e : ℕ) : ℤ) : ℚ) : ℚ[X]) = C (d : ℚ) * C (e : ℚ) * 1 := by simp
  simp only [eq_intCast]
  rw [this]
  simp only [Int.cast_natCast]
  linear_combination (C (d : ℚ) * C (e : ℚ)) * hab

/-- USA TST 2014 Problem 6. For every integer `N` there are a prime `p` and a sum-free multiplicative
subgroup `S` of `F_p` with `|S| ≥ N`. Here `S = {1, α, α^2, ...}` for a nonzero residue `α`, and there
are no `a, b, c ∈ S` (not necessarily distinct) with `a + b = c`. -/
theorem tst2014_p6 (N : ℤ) :
    ∃ p : ℕ, p.Prime ∧ ∃ S : Set (ZMod p),
      (∃ α : ZMod p, α ≠ 0 ∧ S = Set.range fun i : ℕ => α ^ i) ∧
      (¬ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b = c) ∧ N ≤ (S.ncard : ℤ) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N ≤ ((2 ^ (k + 1) : ℕ) : ℤ) := by
    refine ⟨N.toNat, ?_⟩
    have h1 : N.toNat < 2 ^ N.toNat := Nat.lt_two_pow_self
    have h2 : 2 ^ N.toNat ≤ 2 ^ (N.toNat + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨R, hR, A, B, hAB⟩ := bezout k
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd
    (n := (2 * R) ^ 2 ^ k + 1) (by have : 0 < (2 * R) ^ 2 ^ k := by positivity
                                   omega)
  haveI : Fact p.Prime := ⟨hp⟩
  have hpR : ¬ p ∣ 2 * R := by
    intro h
    have h1 : p ∣ (2 * R) ^ 2 ^ k := dvd_pow h (by positivity)
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 hpd))
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    apply hpR
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [h, zero_mul]
  have hR0 : (R : ZMod p) ≠ 0 := by
    intro h
    apply hpR
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [h, mul_zero]
  set y : ZMod p := ((2 * R : ℕ) : ZMod p) with hy
  have hy0 : y ≠ 0 := by rw [hy]; push_cast; exact mul_ne_zero hp2 hR0
  have hy1 : y ^ 2 ^ k = -1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).2 hpd
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this
    exact eq_neg_of_add_eq_zero_left this
  have hy2 : y ^ 2 ^ (k + 1) = 1 := by rw [pow_succ, pow_mul, hy1]; norm_num
  have hord : orderOf y = 2 ^ (k + 1) := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime_pow _ hy2
    rw [hy1]
    intro h
    apply hp2
    linear_combination -h
  refine ⟨p, hp, Set.range fun i : ℕ => y ^ i, ⟨y, hy0, rfl⟩, ?_, ?_⟩
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, _, ⟨c, rfl⟩, h⟩
    simp only at h
    have hc0 : y ^ c ≠ 0 := pow_ne_zero _ hy0
    have hn : ∀ i : ℕ, (y ^ i) ^ 2 ^ (k + 1) = 1 := fun i => by
      rw [← pow_mul, mul_comm, pow_mul, hy2, one_pow]
    have h1 : (y ^ a / y ^ c) ^ 2 ^ (k + 1) = 1 := by rw [div_pow, hn, hn, div_one]
    have h2 : (1 - y ^ a / y ^ c) ^ 2 ^ (k + 1) = 1 := by
      have : 1 - y ^ a / y ^ c = y ^ b / y ^ c := by field_simp; linear_combination -h
      rw [this, div_pow, hn, hn, div_one]
    have h3 := congrArg (aeval (y ^ a / y ^ c)) hAB
    simp only [map_add, map_mul, map_sub, map_pow, aeval_X, map_one, h1, h2, sub_self, mul_zero,
      add_zero] at h3
    apply hR0
    simpa using h3.symm
  · have h1 : (Set.range fun i : ℕ => y ^ i).ncard = 2 ^ (k + 1) := by
      have hf : IsOfFinOrder y := isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, hy2⟩
      have h2 := Nat.card_congr (finEquivPowers hf)
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hord] at h2
      rw [h2, ← Submonoid.coe_powers]
      exact (Nat.card_coe_set_eq _).symm
    rw [h1]; exact hk

#print axioms tst2014_p6
