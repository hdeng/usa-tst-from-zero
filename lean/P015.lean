import Mathlib

open Finset Polynomial

/-- Step 2: writing a polynomial with the blocks `(X - 1)(X - 2)...`, up to a multiple of the next. -/
lemma blocks (P : ℤ[X]) (K : ℕ) : ∃ c : ℕ → ℤ, ∃ R : ℤ[X],
    P = ∑ k ∈ range K, C (c k) * ∏ j ∈ range k, (X - C ((j : ℤ) + 1))
      + (∏ j ∈ range K, (X - C ((j : ℤ) + 1))) * R := by
  induction K with
  | zero => exact ⟨0, P, by simp⟩
  | succ K ih =>
    obtain ⟨c, R, h⟩ := ih
    obtain ⟨R', hR'⟩ : (X - C ((K : ℤ) + 1)) ∣ R - C (R.eval ((K : ℤ) + 1)) := X_sub_C_dvd_sub_C_eval
    refine ⟨fun k => if k = K then R.eval ((K : ℤ) + 1) else c k, R', ?_⟩
    rw [sum_range_succ, prod_range_succ]
    simp only [ite_true]
    rw [sum_congr rfl (fun k hk => by rw [ite_eq_right (mem_range.1 hk).ne])]
    have h2 : R = (X - C ((K : ℤ) + 1)) * R' + C (R.eval ((K : ℤ) + 1)) := by rw [← hR']; ring
    conv_lhs => rw [h, h2]
    ring

lemma block_val (k t : ℕ) : ∏ j ∈ range k, (((t : ℤ) + 1) - ((j : ℤ) + 1))
    = ((k.factorial * t.choose k : ℕ) : ℤ) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, Nat.descFactorial_succ]
    rcases Nat.lt_or_ge t k with h | h
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp
    · push_cast [Nat.cast_sub h]; ring

/-- Steps 3 and 4: the number of signatures modulo any `n > 0`. -/
lemma count (n : ℕ) (hn : 0 < n) :
    {s : Fin n → ZMod n | ∃ f : ℤ[X], ∀ i : Fin n, s i = ((f.eval (((i : ℕ) : ℤ) + 1) : ℤ) : ZMod n)}.ncard
      = ∏ k ∈ range n, n / (k.factorial.gcd n) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let Φ : (∀ k : Fin n, Fin (n / ((k : ℕ).factorial.gcd n))) → (Fin n → ZMod n) := fun c i =>
    ∑ k : Fin n, (((c k : ℕ) * ((k : ℕ).factorial * (i : ℕ).choose k) : ℕ) : ZMod n)
  have hg : ∀ k : ℕ, 0 < k.factorial.gcd n := fun k => Nat.gcd_pos_of_pos_right _ hn
  have hdiv : ∀ k : ℕ, n ∣ n / (k.factorial.gcd n) * k.factorial := by
    intro k
    obtain ⟨w, hw⟩ := Nat.gcd_dvd_left k.factorial n
    refine ⟨w, ?_⟩
    calc n / (k.factorial.gcd n) * k.factorial = n / (k.factorial.gcd n) * (k.factorial.gcd n * w) := by rw [← hw]
      _ = (n / (k.factorial.gcd n) * k.factorial.gcd n) * w := by ring
      _ = n * w := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  have hinj : Function.Injective Φ := by
    intro c c' h
    have key : ∀ m : ℕ, ∀ k : Fin n, (k : ℕ) = m → c k = c' k := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
      intro k hk
      have h1 := congrFun h k
      simp only [Φ] at h1
      rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase univ (fun j : Fin n =>
        (((c' j : ℕ) * ((j : ℕ).factorial * (k : ℕ).choose j) : ℕ) : ZMod n)) (mem_univ k)] at h1
      have h2 : ∑ j ∈ univ.erase k, (((c j : ℕ) * ((j : ℕ).factorial * (k : ℕ).choose j) : ℕ) : ZMod n)
          = ∑ j ∈ univ.erase k, (((c' j : ℕ) * ((j : ℕ).factorial * (k : ℕ).choose j) : ℕ) : ZMod n) := by
        apply sum_congr rfl
        intro j hj
        have hjk : (j : ℕ) ≠ k := fun h' => (mem_erase.1 hj).1 (Fin.ext h')
        rcases Nat.lt_or_ge j k with h3 | h3
        · rw [ih j (hk ▸ h3) j rfl]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [h2] at h1
      have h3 := add_right_cancel h1
      rw [Nat.choose_self, mul_one, ZMod.natCast_eq_natCast_iff] at h3
      have h4 := Nat.ModEq.cancel_right_div_gcd hn h3
      rw [Nat.gcd_comm] at h4
      exact Fin.ext (h4.eq_of_lt_of_lt (c k).2 (c' k).2)
    funext k
    exact key k k rfl
  have hrange : {s : Fin n → ZMod n | ∃ f : ℤ[X], ∀ i : Fin n, s i = ((f.eval (((i : ℕ) : ℤ) + 1) : ℤ) : ZMod n)}
      = Set.range Φ := by
    ext s
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨c, R, hc⟩ := blocks f n
      have hq : ∀ k : ℕ, 0 < n / (k.factorial.gcd n) := fun k =>
        Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right _ _)) (hg k)
      refine ⟨fun k => ⟨(c k % (n / ((k : ℕ).factorial.gcd n) : ℕ)).toNat, ?_⟩, ?_⟩
      · have h1 : (0 : ℤ) < (n / ((k : ℕ).factorial.gcd n) : ℕ) := by exact_mod_cast hq k
        have h2 := Int.emod_lt_of_pos (c k) h1
        have h3 := Int.emod_nonneg (c k) h1.ne'
        omega
      · funext i
        rw [hf i, hc, eval_add, eval_finsetSum, eval_mul, eval_prod]
        simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, block_val]
        have h0 : ((n.factorial * (i : ℕ).choose n : ℕ) : ℤ) * R.eval (((i : ℕ) : ℤ) + 1) = 0 := by
          rw [Nat.choose_eq_zero_of_lt i.2]; simp
        rw [h0, add_zero]
        simp only [Φ]
        rw [← Fin.sum_univ_eq_sum_range (fun k => c k * ((k.factorial * (i : ℕ).choose k : ℕ) : ℤ)) n, Int.cast_sum]
        apply sum_congr rfl
        intro k _
        have h1 : (0 : ℤ) < (n / ((k : ℕ).factorial.gcd n) : ℕ) := by exact_mod_cast hq k
        have h3 := Int.emod_nonneg (c k) h1.ne'
        have h4 : (((c k % (n / ((k : ℕ).factorial.gcd n) : ℕ)).toNat * ((k : ℕ).factorial * (i : ℕ).choose k) : ℕ) : ZMod n)
            = (((c k % (n / ((k : ℕ).factorial.gcd n) : ℕ)) * (((k : ℕ).factorial * (i : ℕ).choose k : ℕ) : ℤ) : ℤ) : ZMod n) := by
          conv_rhs => rw [← Int.toNat_of_nonneg h3]
          push_cast; rfl
        rw [h4, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
        have h5 : ((n : ℕ) : ℤ) ∣ ((n / ((k : ℕ).factorial.gcd n) : ℕ) : ℤ) * ((k : ℕ).factorial : ℕ) := by
          exact_mod_cast hdiv k
        have h6 := Int.emod_add_mul_ediv (c k) (n / ((k : ℕ).factorial.gcd n) : ℕ)
        have h7 : c k = c k % (n / ((k : ℕ).factorial.gcd n) : ℕ) + (n / ((k : ℕ).factorial.gcd n) : ℕ) * (c k / (n / ((k : ℕ).factorial.gcd n) : ℕ)) := h6.symm
        generalize hA : c k % (n / ((k : ℕ).factorial.gcd n) : ℕ) = A at *
        generalize hB : c k / (n / ((k : ℕ).factorial.gcd n) : ℕ) = B at *
        rw [h7]
        have h8 := (h5.mul_right (B * ((i : ℕ).choose k : ℕ)))
        convert h8 using 1
        push_cast; ring
    · rintro ⟨c, rfl⟩
      refine ⟨∑ k : Fin n, C ((c k : ℕ) : ℤ) * ∏ j ∈ range (k : ℕ), (X - C ((j : ℤ) + 1)), fun i => ?_⟩
      rw [eval_finsetSum]
      simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, block_val, Φ]
      push_cast; rfl
  rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Fin.prod_univ_eq_prod_range (fun k => n / (k.factorial.gcd n)) n

/-- Steps 5 and 6: how often each prime occurs. -/
lemma exps (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) (hcube : ¬ p ^ 3 ∣ n) :
    ∑ k ∈ range n, (n / (k.factorial.gcd n)).factorization p = if p ^ 2 ∣ n then 3 * p else p := by
  have hv : ∀ k : ℕ, (n / (k.factorial.gcd n)).factorization p
      = n.factorization p - k.factorial.factorization p := by
    intro k
    rw [Nat.factorization_div (Nat.gcd_dvd_right _ _), Nat.factorization_gcd k.factorial_ne_zero hn.ne']
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply]
    omega
  have h1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn.ne').1 hpn
  have h3 : n.factorization p < 3 := by
    by_contra h
    exact hcube ((hp.pow_dvd_iff_le_factorization hn.ne').2 (not_lt.1 h))
  have hk1 : ∀ k : ℕ, 1 ≤ k.factorial.factorization p ↔ p ≤ k := by
    intro k
    rw [← hp.dvd_iff_one_le_factorization k.factorial_ne_zero, hp.dvd_factorial]
  have hcard : ∀ q, q ≤ n → ∑ k ∈ range n, (if k < q then 1 else 0) = q := by
    intro q hq
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have : (range n).filter (· < q) = range q := by ext x; simp; omega
    rw [this, card_range]
  have hple : p ≤ n := Nat.le_of_dvd hn hpn
  simp only [hv]
  split_ifs with h2
  · have h4 : n.factorization p = 2 := by
      have := (hp.pow_dvd_iff_le_factorization hn.ne').1 h2
      omega
    have h2p : 2 * p ≤ n := by
      have := Nat.le_of_dvd hn h2
      have := hp.two_le
      nlinarith
    have hk2 : ∀ k : ℕ, 2 ≤ k.factorial.factorization p ↔ 2 * p ≤ k := by
      intro k
      constructor
      · intro h
        by_contra hlt
        push Not at hlt
        have h5 : k.factorial.factorization p ≤ (2 * p - 1).factorial.factorization p :=
          (Nat.factorization_le_iff_dvd k.factorial_ne_zero (Nat.factorial_ne_zero _)).2
            (Nat.factorial_dvd_factorial (by omega)) p
        have h6 := Nat.factorization_factorial hp (n := 2 * p - 1) (b := 2) (by
          have := hp.two_le
          apply Nat.log_lt_of_lt_pow (by omega)
          have : 2 * p ≤ p ^ 2 := by nlinarith
          omega)
        rw [h6] at h5
        have h7 : (2 * p - 1) / p < 2 := by
          rw [Nat.div_lt_iff_lt_mul hp.pos]
          have := hp.pos; omega
        have h8 : Ico 1 2 = {1} := rfl
        rw [h8, sum_singleton, pow_one] at h5
        omega
      · intro h
        rw [← hp.pow_dvd_iff_le_factorization k.factorial_ne_zero]
        have h5 : p.factorial * p.factorial ∣ (p + p).factorial := Nat.factorial_mul_factorial_dvd_factorial_add p p
        have h6 : p ∣ p.factorial := Nat.dvd_factorial hp.pos le_rfl
        rw [pow_two]
        exact ((mul_dvd_mul h6 h6).trans h5).trans (Nat.factorial_dvd_factorial (by omega))
    have h5 : ∀ k ∈ range n, n.factorization p - k.factorial.factorization p
        = (if k < p then 1 else 0) + (if k < 2 * p then 1 else 0) := by
      intro k _
      have h6 := hk1 k
      have h7 := hk2 k
      rw [h4]
      split_ifs <;> omega
    rw [sum_congr rfl h5, sum_add_distrib, hcard p hple, hcard _ h2p]; ring
  · have h4 : n.factorization p = 1 := by
      by_contra h
      exact h2 ((hp.pow_dvd_iff_le_factorization hn.ne').2 (by omega))
    have h5 : ∀ k ∈ range n, n.factorization p - k.factorial.factorization p = if k < p then 1 else 0 := by
      intro k _
      have h6 := hk1 k
      rw [h4]
      split_ifs <;> omega
    rw [sum_congr rfl h5, hcard p hple]

/-- USA TST 2008 Problem 9. Let `n` be a positive integer not divisible by the cube of a prime. The
number of sequences modulo `n` that are the signature `(f(1), ..., f(n))` of a polynomial `f` with
integer coefficients is the product, over the primes `p` dividing `n`, of `p ^ (3 p)` if `p ^ 2`
divides `n` and of `p ^ p` otherwise. The index `i : Fin n` stands for the input `i + 1`. -/
theorem tst2008_p9 (n : ℕ) (hn : 0 < n) (hcube : ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ n) :
    {s : Fin n → ZMod n | ∃ f : ℤ[X], ∀ i : Fin n, s i = ((f.eval (((i : ℕ) : ℤ) + 1) : ℤ) : ZMod n)}.ncard
      = ∏ p ∈ n.primeFactors, if p ^ 2 ∣ n then p ^ (3 * p) else p ^ p := by
  rw [count n hn]
  have h1 : ∀ k ∈ range n, n / (k.factorial.gcd n)
      = ∏ p ∈ n.primeFactors, p ^ (n / (k.factorial.gcd n)).factorization p := by
    intro k _
    have h2 : n / (k.factorial.gcd n) ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
    have h3 : n / (k.factorial.gcd n) ≠ 0 := fun h => hn.ne' (Nat.eq_zero_of_zero_dvd (h ▸ h2))
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self h3]
    apply Finsupp.prod_of_support_subset
    · rw [Nat.support_factorization]; exact Nat.primeFactors_mono h2 hn.ne'
    · intro i _; exact pow_zero i
  rw [prod_congr rfl h1, prod_comm]
  apply prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  rw [prod_pow_eq_pow_sum, exps n p hn hp'.1 hp'.2.1 (hcube p hp'.1)]
  split_ifs <;> rfl

#print axioms tst2008_p9
