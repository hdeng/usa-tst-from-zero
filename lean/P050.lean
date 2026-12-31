import Mathlib

open Finset Polynomial

/-- The value of the `n`-th cyclotomic polynomial at `a`. -/
noncomputable def F (n : ℕ) (a : ℤ) : ℤ := (cyclotomic n ℤ).eval a

lemma F_real (n : ℕ) (a : ℤ) : (cyclotomic n ℝ).eval (a : ℝ) = (F n a : ℝ) := by
  rw [← map_cyclotomic_int n ℝ, F, eval_intCast_map]; rfl

/-- Step 6. A prime factor `p` of `F` that divides an earlier `a^i - 1` divides `n`, and
`n = p^k m` where `m` is the order of `a` modulo `p`. -/
lemma old_prime (n : ℕ) (a : ℤ) (hn : 0 < n) (p : ℕ) (hp : p.Prime) (h : (p : ℤ) ∣ F n a)
    (i : ℕ) (hi : 0 < i) (hin : i < n) (h' : (p : ℤ) ∣ a ^ i - 1) :
    ∃ k m, 0 < k ∧ n = p ^ k * m ∧ ¬ p ∣ m ∧ orderOf (a : ZMod p) = m := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  haveI : NeZero (m : ZMod p) := ⟨fun h => hm ((ZMod.natCast_eq_zero_iff _ _).1 h)⟩
  have h1 : (cyclotomic (p ^ k * m) (ZMod p)).IsRoot (a : ZMod p) := by
    rw [← hnm, IsRoot.def, ← map_cyclotomic_int n (ZMod p), eval_intCast_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  have h2 := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP.1 h1).eq_orderOf
  refine ⟨k, m, ?_, hnm, hm, h2.symm⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exfalso
    rw [hk, pow_zero, one_mul] at hnm
    have h3 : (a : ZMod p) ^ i = 1 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h'
      push_cast at this
      exact sub_eq_zero.1 this
    have := Nat.le_of_dvd hi (h2 ▸ orderOf_dvd_of_pow_eq_one h3)
    omega
  · exact hk

/-- Step 5: `F` divides `1 + b + ... + b^(p-1)` with `b = a^(n/p)`. -/
lemma F_dvd_geom (d p : ℕ) (hp : p.Prime) (hd : 0 < d) (a : ℤ) (ha : 2 ≤ a) :
    F (d * p) a ∣ ∑ i ∈ range p, (a ^ d) ^ i := by
  have h1 := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ (d := d) (n := d * p)
    (Nat.mem_properDivisors.2 ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hd hp.one_lt⟩)
  have h2 := eval_dvd (x := a) h1
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h2
  have h3 : a ^ (d * p) - 1 = (a ^ d - 1) * ∑ i ∈ range p, (a ^ d) ^ i := by
    rw [pow_mul, mul_comm, geom_sum_mul]
  rw [h3] at h2
  have h4 : a ^ d - 1 ≠ 0 := by
    have : a ^ 1 ≤ a ^ d := pow_le_pow_right₀ (by linarith) hd
    rw [pow_one] at this
    intro h; linarith
  exact (mul_dvd_mul_iff_left h4).1 h2

/-- Step 7. -/
lemma not_sq (n : ℕ) (a : ℤ) (hn : 3 ≤ n) (ha : 2 ≤ a) (p : ℕ) (hp : p.Prime) (k m : ℕ) (hk : 0 < k)
    (hnm : n = p ^ k * m) (hord : orderOf (a : ZMod p) = m) : ¬ (p : ℤ) ^ 2 ∣ F n a := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro h
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hd : 0 < p ^ k * m := Nat.mul_pos (pow_pos hp.pos _) hm
  have h1 : (p : ℤ) ^ 2 ∣ ∑ i ∈ range p, (a ^ (p ^ k * m)) ^ i := by
    refine h.trans ?_
    rw [hnm, show p ^ (k + 1) * m = p ^ k * m * p by ring]
    exact F_dvd_geom _ p hp hd a ha
  have h2 : (p : ℤ) ∣ a ^ (p ^ k * m) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [mul_comm, pow_mul, ← hord, pow_orderOf_eq_one, one_pow, sub_self]
  rcases hp.eq_two_or_odd' with h3 | h3
  · have hm1 : m = 1 := by
      have ha0 : (a : ZMod p) ≠ 0 := by
        intro h0
        rw [h0, orderOf_zero] at hord
        omega
      have := ZMod.orderOf_dvd_card_sub_one ha0
      rw [hord, h3] at this
      exact Nat.dvd_one.1 this
    subst h3
    rw [hm1, mul_one] at hnm h1 h2
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
      rcases k with _ | k
      · rw [hnm] at hn; norm_num at hn
      · exact ⟨k, rfl⟩
    rw [pow_succ 2 k, pow_mul] at h1 h2
    rw [sum_range_succ, sum_range_succ, sum_range_zero] at h1
    push_cast at h1 h2
    generalize a ^ 2 ^ k = c at h1 h2
    rcases Int.even_or_odd' c with ⟨e, he | he⟩
    · subst he; ring_nf at h2; omega
    · subst he
      have : (2 * e + 1) ^ 2 = 4 * (e * e + e) + 1 := by ring
      rw [this, pow_zero, pow_one] at h1; omega
  · obtain ⟨t, ht⟩ := h2
    have h4 : a ^ (p ^ k * m) = 1 + p * t := by linarith
    have h5 := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) t h3
    simp only [one_pow, mul_one] at h5
    rw [h4] at h1
    have h6 := dvd_sub h1 h5
    rw [sub_sub_cancel] at h6
    have h7 : p ^ 2 ∣ p := by exact_mod_cast h6
    have := Nat.le_of_dvd hp.pos h7
    nlinarith [hp.two_le]

/-- Steps 4 to 13: for `a ≥ 2`, `n ≥ 3` only `(2, 6)` has no new prime. -/
lemma main (a : ℤ) (n : ℕ) (ha : 2 ≤ a) (hn : 3 ≤ n)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a ^ n - 1 → ∃ m, 0 < m ∧ m < n ∧ (p : ℤ) ∣ a ^ m - 1) :
    a = 2 ∧ n = 6 := by
  have haR : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by linarith : (1 : ℤ) < a)
  have hφ : 0 < n.totient := Nat.totient_pos.2 (by omega)
  have hlow : (a - 1) ^ n.totient < F n a := by
    have h1 := sub_one_pow_totient_lt_cyclotomic_eval (n := n) (by omega) haR
    rw [F_real] at h1
    exact_mod_cast h1
  have hF1 : 1 < F n a := lt_of_le_of_lt (one_le_pow₀ (by linarith)) hlow
  have hFd : F n a ∣ a ^ n - 1 := by
    have := eval_dvd (x := a) (cyclotomic.dvd_X_pow_sub_one n ℤ)
    simpa [F] using this
  have hold : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ F n a →
      ∃ k m, 0 < k ∧ n = p ^ k * m ∧ ¬ p ∣ m ∧ orderOf (a : ZMod p) = m := by
    intro p hp hpF
    obtain ⟨i, hi, hin, h'⟩ := h p hp (hpF.trans hFd)
    exact old_prime n a (by omega) p hp hpF i hi hin h'
  -- the largest prime factor of `n`
  have hlt : ∀ p q : ℕ, p.Prime → q.Prime → (p : ℤ) ∣ F n a → (q : ℤ) ∣ F n a → p ≠ q → q < p := by
    intro p q hp hq hpF hqF hpq
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, m, hk, hnm, hm, hord⟩ := hold p hp hpF
    obtain ⟨k', m', hk', hnm', -, -⟩ := hold q hq hqF
    have h1 : q ∣ p ^ k * m := by
      rw [← hnm, hnm']; exact (dvd_pow_self q hk'.ne').mul_right _
    have h2 : q ∣ m := by
      rcases hq.dvd_mul.1 h1 with h3 | h3
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h3)).symm hpq
      · exact h3
    have ha0 : (a : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, orderOf_zero] at hord
      rw [← hord] at hm; exact hm (dvd_zero _)
    have h3 := ZMod.orderOf_dvd_card_sub_one ha0
    rw [hord] at h3
    have := Nat.le_of_dvd (by have := hp.two_le; omega) (h2.trans h3)
    have := hp.two_le
    omega
  -- step 8
  obtain ⟨p, hp, hFp⟩ : ∃ p : ℕ, p.Prime ∧ F n a = p := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, F n a = N := ⟨(F n a).toNat, by omega⟩
    obtain ⟨p, hp, N', hN'⟩ := Nat.exists_prime_and_dvd (show N ≠ 1 by rintro rfl; rw [hN] at hF1; simp at hF1)
    have hpF : (p : ℤ) ∣ F n a := by rw [hN, hN']; exact ⟨N', by push_cast; ring⟩
    refine ⟨p, hp, ?_⟩
    by_cases h1 : N' = 1
    · rw [hN, hN', h1, mul_one]
    · exfalso
      obtain ⟨q, hq, N'', hN''⟩ := Nat.exists_prime_and_dvd h1
      have hqF : (q : ℤ) ∣ F n a := by rw [hN, hN', hN'']; exact ⟨p * N'', by push_cast; ring⟩
      by_cases hpq : p = q
      · obtain ⟨k, m, hk, hnm, _, hord⟩ := hold p hp hpF
        apply not_sq n a hn ha p hp k m hk hnm hord
        rw [hN, hN', hN'', ← hpq]; exact ⟨N'', by push_cast; ring⟩
      · have h2 := hlt p q hp hq hpF hqF hpq
        have h3 := hlt q p hq hp hqF hpF (Ne.symm hpq)
        omega
  obtain ⟨k, m, hk, hnm, hm, hord⟩ := hold p hp (hFp ▸ dvd_rfl)
  have hp2 := hp.two_le
  have hpn : p ∣ n := by rw [hnm]; exact (dvd_pow_self p hk.ne').mul_right _
  have hφp : p - 1 ≤ n.totient := by
    rw [← Nat.totient_prime hp]
    exact Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd hpn)
  have hexp : p - 1 < 2 ^ (p - 1) := Nat.lt_two_pow_self
  -- step 10
  have ha2 : a = 2 := by
    by_contra hne
    have h1 : (2 : ℤ) ^ (p - 1) ≤ (a - 1) ^ n.totient :=
      (pow_le_pow_right₀ (by norm_num) hφp).trans (pow_le_pow_left₀ (by norm_num) (by omega) _)
    rw [hFp] at hlow
    have h2 : (2 : ℤ) ^ (p - 1) < p := h1.trans_lt hlow
    have h3 : 2 ^ (p - 1) < p := by exact_mod_cast h2
    omega
  subst ha2
  refine ⟨rfl, ?_⟩
  -- step 11
  have hpodd : p ≠ 2 := by
    rintro rfl
    have h1 : ((2 : ℕ) : ℤ) ∣ 2 ^ n - 1 := by
      have := hFd; rw [hFp] at this; exact this
    have h2 : ((2 : ℕ) : ℤ) ∣ 2 ^ n := by
      push_cast; exact dvd_pow_self 2 (by omega)
    have h3 := dvd_sub h2 h1
    rw [sub_sub_cancel] at h3
    norm_num at h3
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hd : n = p ^ k * m * p := by rw [hnm]; ring
  obtain ⟨d, hdd⟩ : ∃ d, d = p ^ k * m := ⟨_, rfl⟩
  rw [← hdd] at hd
  have hd0 : 0 < d := hdd ▸ Nat.mul_pos (pow_pos hp.pos _) hm0
  have hφd : 0 < d.totient := Nat.totient_pos.2 hd0
  have hbig : ((2 : ℤ) ^ p - 1) ^ d.totient ≤ F d (2 ^ p) := by
    have h0 : (1 : ℝ) < (((2 : ℤ) ^ p : ℤ) : ℝ) := by
      push_cast; exact one_lt_pow₀ (by norm_num) hp.ne_zero
    have h1 := sub_one_pow_totient_le_cyclotomic_eval h0 d
    rw [F_real] at h1
    exact_mod_cast h1
  have h2p : p + 1 < 2 ^ p := by
    have h1 : 2 ^ p = 2 * 2 ^ (p - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have h2p' : (p : ℤ) + 1 < 2 ^ p := by exact_mod_cast h2p
  have hexpand : F d (2 ^ p) = (expand ℤ p (cyclotomic d ℤ)).eval 2 := by
    rw [expand_eval, F]
  by_cases hpd : p ∣ d
  · exfalso
    rw [expand_cyclotomic_of_dvd hpd, ← hd] at hexpand
    have h1 : F d (2 ^ p) = p := hexpand.trans hFp
    rw [h1] at hbig
    have h3 : ((2 : ℤ) ^ p - 1) ^ 1 ≤ (2 ^ p - 1) ^ d.totient := pow_le_pow_right₀ (by linarith) hφd
    rw [pow_one] at h3
    linarith
  · have hk0 : k = 0 := by
      by_contra hk0
      exact hpd (hdd ▸ (dvd_pow_self p hk0).mul_right _)
    rw [hk0, pow_zero, one_mul] at hdd
    rw [cyclotomic_expand_eq_cyclotomic_mul hp hpd, ← hd, eval_mul] at hexpand
    have h1 : F d (2 ^ p) = p * F d 2 := by rw [hexpand, ← hFp]; rfl
    have h3 : F d 2 ≤ 3 ^ d.totient := by
      have h4 := cyclotomic_eval_le_add_one_pow_totient (q := ((2 : ℤ) : ℝ)) (by norm_num) d
      rw [F_real] at h4
      have h5 : (((2 : ℤ) : ℝ) + 1) = ((3 : ℤ) : ℝ) := by norm_num
      rw [h5] at h4
      exact_mod_cast h4
    have hp5 : p < 5 := by
      by_contra hp5
      push Not at hp5
      have h4 : 3 * p + 1 < 2 ^ p := by
        clear * - hp5
        induction p, hp5 using Nat.le_induction with
        | base => norm_num
        | succ q hq ih => rw [pow_succ]; omega
      have h4' : 3 * (p : ℤ) < 2 ^ p - 1 := by
        have : 3 * (p : ℤ) + 1 < 2 ^ p := by exact_mod_cast h4
        linarith
      obtain ⟨s, hs⟩ : ∃ s, d.totient = s + 1 := ⟨d.totient - 1, by omega⟩
      rw [h1] at hbig
      rw [hs] at hbig h3
      have h6 : (3 : ℤ) ^ s ≤ (2 ^ p - 1) ^ s := pow_le_pow_left₀ (by norm_num) (by linarith) _
      have h7 : (0 : ℤ) < 3 ^ s := by positivity
      have h8 : (p : ℤ) * F d 2 ≤ p * 3 ^ (s + 1) := mul_le_mul_of_nonneg_left h3 (by positivity)
      have h9 : (3 * (p : ℤ)) * 3 ^ s < (2 ^ p - 1) * 3 ^ s := mul_lt_mul_of_pos_right h4' h7
      have h10 : ((2 : ℤ) ^ p - 1) * 3 ^ s ≤ (2 ^ p - 1) * (2 ^ p - 1) ^ s :=
        mul_le_mul_of_nonneg_left h6 (by linarith)
      rw [pow_succ] at hbig h8
      linarith
    -- step 12
    have hp3 : p = 3 := by
      interval_cases p
      · exact absurd rfl hpodd
      · rfl
      · exact absurd hp (by norm_num)
    subst hp3
    have h2 : orderOf (((2 : ℤ) : ZMod 3)) = 2 := by
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      apply orderOf_eq_prime <;> decide
    rw [h2] at hord
    rw [hd, hdd, ← hord]

/-- USA TST 2012 Problem 8. The positive integers `a, n` such that every prime divisor `p` of
`a^n - 1` divides `a^m - 1` for some positive integer `m < n` are: `a = 1` with `n ≥ 2`; `(2, 1)`;
`(2^k - 1, 2)` with `k ≥ 2`; and `(2, 6)`. (Every prime divides `0`, so for `a = 1` all primes are
considered.) -/
theorem tst2012_p8 (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (a : ℤ) ^ n - 1 →
      ∃ m : ℕ, 0 < m ∧ m < n ∧ (p : ℤ) ∣ (a : ℤ) ^ m - 1) ↔
    (a = 1 ∧ 2 ≤ n) ∨ (a = 2 ∧ n = 1) ∨ (∃ k, 2 ≤ k ∧ a = 2 ^ k - 1 ∧ n = 2) ∨ (a = 2 ∧ n = 6) := by
  constructor
  · intro h
    rcases Nat.lt_or_ge a 2 with ha2 | ha2
    · left
      have ha1 : a = 1 := by omega
      refine ⟨ha1, ?_⟩
      obtain ⟨m, hm, hmn, _⟩ := h 2 Nat.prime_two (by simp [ha1])
      omega
    right
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl
      · left
        refine ⟨?_, rfl⟩
        by_contra hne
        obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (show a - 1 ≠ 1 by omega)
        obtain ⟨m, hm, hmn, _⟩ := h p hp (by
          rw [pow_one]
          have := Int.natCast_dvd_natCast.2 hpa
          rwa [Nat.cast_sub ha, Nat.cast_one] at this)
        omega
      · right; left
        have h1 : a + 1 = 2 ^ (a + 1).primeFactorsList.length := by
          apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
          intro p hp hpa
          have h2 : (p : ℤ) ∣ (a : ℤ) + 1 := by exact_mod_cast hpa
          obtain ⟨m, hm, hmn, h3⟩ := h p hp (by
            rw [show (a : ℤ) ^ 2 - 1 = (a + 1) * (a - 1) by ring]; exact h2.mul_right _)
          have hm1 : m = 1 := by omega
          rw [hm1, pow_one] at h3
          have h4 := dvd_sub h2 h3
          rw [show (a : ℤ) + 1 - (a - 1) = ((2 : ℕ) : ℤ) by push_cast; ring] at h4
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (Int.natCast_dvd_natCast.1 h4)
        generalize (a + 1).primeFactorsList.length = k at h1
        refine ⟨k, ?_, by omega, rfl⟩
        by_contra hk
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> norm_num at h1 <;> omega
    · right; right
      have := main a n (by exact_mod_cast ha2) hn3 h
      exact ⟨by exact_mod_cast this.1, this.2⟩
  · rintro (⟨rfl, h2⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, hak, rfl⟩ | ⟨rfl, rfl⟩) p hp h
    · exact ⟨1, one_pos, by omega, by simp⟩
    · exfalso
      norm_num at h
      have h1 : p ∣ 1 := by
        rw [← Int.natCast_dvd_natCast]
        simpa using h
      exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
    · refine ⟨1, one_pos, by norm_num, ?_⟩
      rw [pow_one]
      have h2k : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 : (a : ℤ) = 2 ^ k - 1 := by
        rw [hak, Nat.cast_sub (by omega)]; push_cast; ring
      rw [show (a : ℤ) ^ 2 - 1 = (a - 1) * (a + 1) by ring] at h
      rcases Int.Prime.dvd_mul' hp h with h2 | h2
      · exact h2
      · rw [h1, sub_add_cancel] at h2
        have h3 : p ∣ 2 ^ k := by exact_mod_cast h2
        have h4 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h3)
        rw [h4, h1, show (2 : ℤ) ^ k - 1 - 1 = 2 ^ k - 2 by ring]
        exact dvd_sub (dvd_pow_self _ (by omega)) dvd_rfl
    · have h1 : (p : ℤ) ∣ ((3 * 3 * 7 : ℕ) : ℤ) := by norm_num at h ⊢; exact h
      have h2 := Int.natCast_dvd_natCast.1 h1
      have h3 : p = 3 ∨ p = 7 := by
        rcases hp.dvd_mul.1 h2 with h4 | h4
        · left
          rcases hp.dvd_mul.1 h4 with h5 | h5 <;>
            exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h5
        · right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h4
      rcases h3 with rfl | rfl
      · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨3, by norm_num, by norm_num, by norm_num⟩

#print axioms tst2012_p8
