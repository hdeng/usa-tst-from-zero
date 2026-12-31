import Mathlib

/-- Steps 5 to 7. -/
lemma number_step (n : ℕ) (hn : 0 < n) (h : 1 + 2 * 4 ^ n ∣ (2 + 4 ^ n) ^ (2 * n)) : n = 1 := by
  have h3 : ∀ {s : ℕ}, s.Prime → s ∣ 1 + 2 * 4 ^ n → s = 3 := by
    intro s hs hd
    have h1 := hs.dvd_of_dvd_pow (hd.trans h)
    have h2 : s ∣ 3 := by
      have h4 := Nat.dvd_sub (h1.mul_left 2) hd
      have h5 : 2 * (2 + 4 ^ n) - (1 + 2 * 4 ^ n) = 3 := by omega
      rwa [h5] at h4
    exact (Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).1 h2
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : 1 + 2 * 4 ^ n ≠ 0) h3
  set k := (1 + 2 * 4 ^ n).primeFactorsList.length
  have h4 : (4 : ℕ) ∣ 4 ^ n := dvd_pow_self 4 hn.ne'
  have hk : Even k := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨m, hm⟩ := hodd
    rw [hm, pow_succ, pow_mul] at hpow
    have h5 : (3 ^ 2) ^ m % 4 = 1 := by rw [Nat.pow_mod]; norm_num
    omega
  obtain ⟨m, hm⟩ := hk
  rw [hm, pow_add] at hpow
  have h5 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, 3 ^ m = w + 1 := ⟨3 ^ m - 1, by omega⟩
  rw [hw] at hpow
  have h6 : w * (w + 2) = 2 ^ (2 * n + 1) := by
    have : (2 : ℕ) ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ, pow_mul]; norm_num [mul_comm]
    rw [this]; nlinarith
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ h6)
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ h6)
  have ha1 : a = 1 := by
    rcases Nat.lt_or_ge a 2 with h7 | h7
    · interval_cases a
      · rw [ha] at hb
        rcases b with _ | b
        · norm_num at hb
        · rw [pow_succ] at hb; omega
      · rfl
    · have h8 : (4 : ℕ) ∣ w := by rw [ha]; exact pow_dvd_pow 2 h7
      rcases Nat.lt_or_ge b 2 with h9 | h9
      · have hw0 : 0 < w := by rw [ha]; positivity
        interval_cases b <;> norm_num at hb
        omega
      · have h10 : (4 : ℕ) ∣ w + 2 := by rw [hb]; exact pow_dvd_pow 2 h9
        omega
  rw [ha, ha1] at h6
  have h7 : (2 : ℕ) ^ (2 * n + 1) = 2 ^ 3 := by rw [← h6]; norm_num
  have := Nat.pow_right_injective le_rfl h7
  omega

section
open Polynomial

noncomputable def pz (n : ℕ) : ℤ[X] :=
  (X ^ (2 * n) + (X + 1) ^ (2 * n)) + X ^ (2 * n) * (X + 1) ^ (2 * n)
noncomputable def qz (n : ℕ) : ℤ[X] := (X ^ (2 * n) + 1 + (X + 1) ^ (2 * n)) ^ (2 * n)

lemma pz_monic (n : ℕ) (hn : 0 < n) : (pz n).Monic := by
  have hm1 : (X ^ (2 * n) : ℤ[X]).Monic := monic_X_pow _
  have hm0 : (X + 1 : ℤ[X]).Monic := monic_X_add_C (1 : ℤ)
  have hm2 : ((X + 1) ^ (2 * n) : ℤ[X]).Monic := hm0.pow _
  have hd1 : (X ^ (2 * n) : ℤ[X]).natDegree = 2 * n := natDegree_X_pow _
  have hd0 : (X + 1 : ℤ[X]).natDegree = 1 := natDegree_X_add_C (1 : ℤ)
  have hd2 : ((X + 1) ^ (2 * n) : ℤ[X]).natDegree = 2 * n := by
    rw [hm0.natDegree_pow, hd0, mul_one]
  apply Monic.add_of_right (hm1.mul hm2)
  apply degree_lt_degree
  rw [hm1.natDegree_mul hm2, hd1, hd2]
  refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
  rw [hd1, hd2, max_self]; omega

lemma pz_eval (n : ℕ) : (pz n).eval 1 = ((1 + 2 * 4 ^ n : ℕ) : ℤ) := by
  have h4 : (2 : ℤ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  simp only [pz, eval_add, eval_mul, eval_pow, eval_X, eval_one, one_pow,
    show (1 : ℤ) + 1 = 2 from rfl, h4]
  push_cast; ring

lemma qz_eval (n : ℕ) : (qz n).eval 1 = (((2 + 4 ^ n) ^ (2 * n) : ℕ) : ℤ) := by
  have h4 : (2 : ℤ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  simp only [qz, eval_add, eval_pow, eval_X, eval_one, one_pow,
    show (1 : ℤ) + 1 = 2 from rfl, h4]
  push_cast; ring
end

section
open MvPolynomial

/-- `P_n`, with the variables `x, y, z` equal to `X 0, X 1, X 2`. -/
noncomputable def P (n : ℕ) : MvPolynomial (Fin 3) ℚ :=
  (X 0 - X 1) ^ (2 * n) * (X 1 - X 2) ^ (2 * n) + (X 1 - X 2) ^ (2 * n) * (X 2 - X 0) ^ (2 * n)
    + (X 2 - X 0) ^ (2 * n) * (X 0 - X 1) ^ (2 * n)

/-- `Q_n`, with the variables `x, y, z` equal to `X 0, X 1, X 2`. -/
noncomputable def Q (n : ℕ) : MvPolynomial (Fin 3) ℚ :=
  ((X 0 - X 1) ^ (2 * n) + (X 1 - X 2) ^ (2 * n) + (X 2 - X 0) ^ (2 * n)) ^ (2 * n)

/-- Steps 3 and 4: the specialization `x = t + 1, y = 1, z = 0`. -/
lemma special (n : ℕ) (hn : 0 < n) (R : MvPolynomial (Fin 3) ℚ) (h : Q n = R * P n) :
    1 + 2 * 4 ^ n ∣ (2 + 4 ^ n) ^ (2 * n) := by
  have hev : Even (2 * n) := even_two_mul n
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → Polynomial ℚ, v = ![Polynomial.X + 1, 1, 0] := ⟨_, rfl⟩
  have v0 : v 0 = Polynomial.X + 1 := by rw [hv]; rfl
  have v1 : v 1 = 1 := by rw [hv]; rfl
  have v2 : v 2 = 0 := by rw [hv]; rfl
  have h1 := congrArg (aeval v) h
  have hP : aeval v (P n) = (pz n).map (Int.castRingHom ℚ) := by
    simp only [P, map_add, map_mul, map_pow, map_sub, aeval_X, v0, v1, v2, pz, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    rw [show (0 - (Polynomial.X + 1) : Polynomial ℚ) = -(Polynomial.X + 1) by ring, hev.neg_pow]
    ring
  have hQ : aeval v (Q n) = (qz n).map (Int.castRingHom ℚ) := by
    simp only [Q, map_add, map_mul, map_pow, map_sub, aeval_X, v0, v1, v2, qz, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    rw [show (0 - (Polynomial.X + 1) : Polynomial ℚ) = -(Polynomial.X + 1) by ring, hev.neg_pow]
    simp
  rw [map_mul, hP, hQ] at h1
  have h2 : pz n ∣ qz n := (Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective (pz_monic n hn)).1
    ⟨_, by rw [h1, mul_comm]⟩
  have h3 := Polynomial.eval_dvd (x := 1) h2
  rw [pz_eval, qz_eval] at h3
  exact Int.natCast_dvd_natCast.1 h3

/-- USA TST 2012 Problem 5. Among the positive integers `n`, the quotient `Q_n / P_n` is a polynomial
in `x, y, z` with rational coefficients (that is, `Q_n = R * P_n` for such a polynomial `R`) exactly
for `n = 1`. -/
theorem tst2012_p5 (n : ℕ) (hn : 0 < n) :
    (∃ R : MvPolynomial (Fin 3) ℚ, Q n = R * P n) ↔ n = 1 := by
  constructor
  · rintro ⟨R, h⟩
    exact number_step n hn (special n hn R h)
  · rintro rfl
    refine ⟨4, ?_⟩
    simp only [P, Q]
    ring
end

#print axioms tst2012_p5
