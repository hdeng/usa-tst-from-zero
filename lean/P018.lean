import Mathlib

open Finset Polynomial

/-- Step 5: for `L = lcm(1, ..., n)` the numbers `C(L,1), ..., C(L,n)` have no common prime factor. -/
lemma no_common_prime (n L : ℕ) (hL : L = (Icc 1 n).lcm id) (p : ℕ) (hp : p.Prime) (hn : 0 < n)
    (h : ∀ i ∈ Icc 1 n, p ∣ L.choose i) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hL0 : L ≠ 0 := by
    rw [hL]; intro h0
    have h1 := Finset.lcm_eq_zero_iff.1 h0
    simp at h1
  -- `p ^ e` is the exact power of `p` in `L`
  obtain ⟨e, r, hr, hLr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hL0 p hp.ne_one
  have hP : p ^ e ∣ L := ⟨r, hLr⟩
  -- hence `p ^ e ≤ n`
  have hPn : p ^ e ≤ n := by
    have h1 : ∀ s : Finset ℕ, (∀ i ∈ s, i ≠ 0) → ∀ e, p ^ (e + 1) ∣ s.lcm id → ∃ i ∈ s, p ^ (e + 1) ∣ i := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ e h; simp at h; have := hp.one_lt; omega
      | insert a s ha ih =>
        intro h0 e h
        rw [Finset.lcm_insert] at h
        have ha0 : a ≠ 0 := h0 a (mem_insert_self _ _)
        have hs0 : s.lcm id ≠ 0 := by
          intro h1
          obtain ⟨i, hi, hi0⟩ := Finset.lcm_eq_zero_iff.1 h1
          exact h0 i (mem_insert_of_mem hi) hi0
        have h3 : p ^ (e + 1) ∣ a ∨ p ^ (e + 1) ∣ s.lcm id := by
          have h2 : p ^ (e + 1) ∣ Nat.lcm a (s.lcm id) := h
          rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha0 hs0),
            Nat.factorization_lcm ha0 hs0, Finsupp.sup_apply, le_sup_iff] at h2
          rwa [hp.pow_dvd_iff_le_factorization ha0, hp.pow_dvd_iff_le_factorization hs0]
        rcases h3 with h3 | h3
        · exact ⟨a, mem_insert_self _ _, h3⟩
        · obtain ⟨i, hi, hd⟩ := ih (fun i hi => h0 i (mem_insert_of_mem hi)) e h3
          exact ⟨i, mem_insert_of_mem hi, hd⟩
    rcases e with _ | e
    · rw [pow_zero]; exact hn
    · obtain ⟨i, hi, hd⟩ := h1 (Icc 1 n) (fun i hi => by have := (mem_Icc.1 hi).1; omega) e (hL ▸ hP)
      have hi := mem_Icc.1 hi
      exact (Nat.le_of_dvd (by omega) hd).trans hi.2
  -- Lucas
  have hluc : ∀ e, (p ^ e * r).choose (p ^ e) ≡ r [MOD p] := by
    intro e
    induction e with
    | zero => simp; rfl
    | succ e ih =>
      have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
        (n := p ^ (e + 1) * r) (k := p ^ (e + 1))
      have e1 : p ^ (e + 1) * r = p * (p ^ e * r) := by rw [pow_succ]; ring
      have e2 : p ^ (e + 1) = p * p ^ e := pow_succ' p e
      rw [e1, e2, Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.pos,
        Nat.mul_div_cancel_left _ hp.pos, Nat.choose_self, one_mul] at h1
      rw [e1, e2]
      exact h1.trans ih
  have h2 := h (p ^ e) (mem_Icc.2 ⟨Nat.one_le_pow _ _ hp.pos, hPn⟩)
  rw [hLr] at h2
  exact hr (((hluc e).dvd_iff dvd_rfl).1 h2)

/-- Step 1: binomial polynomials take integers to integers. -/
lemma choose_int (i : ℕ) (z : ℤ) :
    ((i.factorial : ℝ))⁻¹ * (descPochhammer ℝ i).eval (z : ℝ) = (Ring.choose z i : ℤ) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose z i
  rw [← eval_eq_smeval] at h1
  rw [← descPochhammer_eval_cast, h1]
  have : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  push_cast [nsmul_eq_mul]
  field_simp

lemma choose_nat (i m : ℕ) :
    ((i.factorial : ℝ))⁻¹ * (descPochhammer ℝ i).eval ((m : ℕ) : ℝ) = (m.choose i : ℝ) := by
  have := choose_int i m
  rw [Ring.choose_natCast, Int.cast_natCast, Int.cast_natCast] at this
  exact this

/-- Steps 2 to 4: the lower bound, for a positive width `m`. -/
lemma lower (n L : ℕ) (hL : L = (Icc 1 n).lcm id) (f : ℝ[X]) (hf : f.natDegree = n)
    (hint : ∀ z : ℤ, ∃ w : ℤ, f.eval (z : ℝ) = w) (b : ℤ) (m : ℕ) :
    ∃ W : ℤ, (L : ℝ) * (f.eval ((b : ℝ) + m) - f.eval (b : ℝ)) = m * W := by
  have h1 := shift_eq_sum_fwdDiff_iter (1 : ℝ) (fun x => f.eval x) m (b : ℝ)
  -- the entries of the difference table are integers
  have hd : ∀ k, ∃ w : ℤ, (fwdDiff (1 : ℝ))^[k] (fun x => f.eval x) (b : ℝ) = w := by
    intro k
    rw [fwdDiff_iter_eq_sum_shift]
    choose w hw using hint
    refine ⟨∑ j ∈ range (k + 1), ((-1) ^ (k - j) * (k.choose j : ℤ)) * w (b + j), ?_⟩
    push_cast
    apply sum_congr rfl
    intro j _
    rw [← hw]; push_cast
    simp [zsmul_eq_mul]
  choose d hd using hd
  have hz : ∀ k, n < k → (fwdDiff (1 : ℝ))^[k] (fun x => f.eval x) (b : ℝ) = 0 := by
    intro k hk
    have := fwdDiff_iter_eq_zero_of_degree_lt (P := f) (n := k) (by omega)
    exact congrFun this _
  have hk : ∀ k, ∃ w : ℤ, (L : ℝ) * ((m.choose (k + 1)) • (fwdDiff (1 : ℝ))^[k + 1] (fun x => f.eval x) (b : ℝ)) = m * w := by
    intro k
    rcases Nat.lt_or_ge n (k + 1) with h | h
    · exact ⟨0, by rw [hz _ h]; simp⟩
    · obtain ⟨q, hq⟩ : k + 1 ∣ L := by
        rw [hL]; exact Finset.dvd_lcm (f := id) (mem_Icc.2 ⟨by omega, h⟩)
      rcases m with _ | m
      · exact ⟨0, by simp⟩
      · refine ⟨q * m.choose k * d (k + 1), ?_⟩
        have h2 : (((m + 1) * m.choose k : ℕ) : ℝ) = ((m + 1).choose (k + 1) * (k + 1) : ℕ) := by
          rw [Nat.add_one_mul_choose_eq]
        rw [hd, hq, nsmul_eq_mul]
        push_cast at h2 ⊢
        linear_combination -(q : ℝ) * d (k + 1) * h2
  choose w hw using hk
  refine ⟨∑ k ∈ range m, w k, ?_⟩
  rw [nsmul_eq_mul, mul_one, sum_range_succ'] at h1
  rw [h1]
  simp only [Nat.choose_zero_right, one_smul, Function.iterate_zero, id]
  rw [add_sub_cancel_right, mul_sum, sum_congr rfl (fun k _ => hw k), ← mul_sum]
  push_cast; rfl

/-- Steps 5 and 6: a polynomial that climbs by exactly `1` over a width of `L`. -/
lemma exists_climb (n L : ℕ) (hn : 0 < n) (hL : L = (Icc 1 n).lcm id) :
    ∃ f : ℝ[X], f.natDegree = n ∧ (∀ z : ℤ, ∃ w : ℤ, f.eval (z : ℝ) = w) ∧
      f.eval 0 = 0 ∧ f.eval (L : ℝ) = 1 := by
  have hL0 : 0 < L := by
    rw [hL, Nat.pos_iff_ne_zero]; intro h0
    have h1 := Finset.lcm_eq_zero_iff.1 h0
    simp at h1
  obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul (Icc 1 n) (fun i => ((L.choose i : ℕ) : ℤ))
  have hgcd : (Icc 1 n).gcd (fun i => ((L.choose i : ℕ) : ℤ)) = 1 := by
    by_contra hne
    have hnn : 0 ≤ (Icc 1 n).gcd (fun i => ((L.choose i : ℕ) : ℤ)) := by
      rw [← Finset.normalize_gcd]; exact Int.nonneg_of_normalize_eq_self (by simp)
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd
      (n := ((Icc 1 n).gcd (fun i => ((L.choose i : ℕ) : ℤ))).natAbs) (by omega)
    apply no_common_prime n L hL p hp hn
    intro i hi
    have h1 : (p : ℤ) ∣ (Icc 1 n).gcd (fun i => ((L.choose i : ℕ) : ℤ)) := Int.natCast_dvd.2 hpd
    exact Int.natCast_dvd_natCast.1 (h1.trans (Finset.gcd_dvd hi))
  rw [hgcd] at hg
  -- make the top coefficient nonzero
  obtain ⟨d, hd, hdn⟩ : ∃ d : ℕ → ℤ, 1 = ∑ i ∈ Icc 1 n, ((L.choose i : ℕ) : ℤ) * d i ∧ d n ≠ 0 := by
    by_cases h0 : g n = 0
    · rcases Nat.lt_or_ge 1 n with h1 | h1
      · refine ⟨fun i => g i + (if i = n then (L : ℤ) else 0) - (if i = 1 then (L.choose n : ℤ) else 0), ?_, ?_⟩
        · simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← hg, mul_ite, mul_zero]
          rw [sum_ite_eq', sum_ite_eq']
          simp [hn, h1.le]; ring
        · simp [h0, h1.ne', hL0.ne']
      · have : n = 1 := by omega
        subst this
        simp [h0] at hg
    · exact ⟨g, hg, h0⟩
  let B : ℕ → ℝ[X] := fun i => C ((i.factorial : ℝ)⁻¹) * descPochhammer ℝ i
  have hB : ∀ i, (B i).natDegree = i := by
    intro i
    have : ((i.factorial : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast i.factorial_ne_zero)
    rw [natDegree_C_mul this, descPochhammer_natDegree]
  have hBe : ∀ i x, (B i).eval x = (i.factorial : ℝ)⁻¹ * (descPochhammer ℝ i).eval x := by
    intro i x; simp [B]
  refine ⟨∑ i ∈ Icc 1 n, C (d i : ℝ) * B i, ?_, ?_, ?_, ?_⟩
  · have h1 : n ∈ Icc 1 n := mem_Icc.2 ⟨hn, le_rfl⟩
    rw [← add_sum_erase _ _ h1]
    have h2 : (C (d n : ℝ) * B n).natDegree = n := by
      rw [natDegree_C_mul (by exact_mod_cast hdn), hB]
    have h3 : (∑ i ∈ (Icc 1 n).erase n, C (d i : ℝ) * B i).natDegree ≤ n - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      have hi1 := mem_erase.1 hi
      have hi2 := mem_Icc.1 hi1.2
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [hB]; omega
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h2]; omega), h2]
  · intro z
    refine ⟨∑ i ∈ Icc 1 n, d i * Ring.choose z i, ?_⟩
    rw [eval_finsetSum]; push_cast
    apply sum_congr rfl
    intro i _
    rw [eval_mul, eval_C, hBe, choose_int]
  · rw [eval_finsetSum]
    apply sum_eq_zero
    intro i hi
    have := choose_nat i 0
    rw [Nat.cast_zero] at this
    rw [eval_mul, eval_C, hBe, this, Nat.choose_eq_zero_of_lt (mem_Icc.1 hi).1]; simp
  · rw [eval_finsetSum]
    have : ((1 : ℤ) : ℝ) = ((∑ i ∈ Icc 1 n, ((L.choose i : ℕ) : ℤ) * d i : ℤ) : ℝ) := by rw [← hd]
    push_cast at this
    rw [this]
    apply sum_congr rfl
    intro i _
    rw [eval_mul, eval_C, hBe, choose_nat, mul_comm]

/-- USA TST 2009 Problem 3. For a positive integer `n`, the largest real number `c` with
`c ≤ |(f(a) - f(b)) / (a - b)|` for all polynomials `f` of degree `n` that take integers to integers
and all integers `a, b` with `f(a) ≠ f(b)` is `c(n) = 1 / lcm(1, 2, ..., n)`.
The polynomials have real coefficients here (such an `f` automatically has rational ones). -/
theorem tst2009_p3 (n : ℕ) (hn : 0 < n) :
    IsGreatest {c : ℝ | ∀ (f : ℝ[X]) (a b : ℤ), f.natDegree = n →
        (∀ z : ℤ, ∃ w : ℤ, f.eval (z : ℝ) = w) → f.eval (a : ℝ) ≠ f.eval (b : ℝ) →
        c ≤ |(f.eval (a : ℝ) - f.eval (b : ℝ)) / ((a : ℝ) - b)|}
      (1 / (((Icc 1 n).lcm id : ℕ) : ℝ)) := by
  obtain ⟨L, hL⟩ : ∃ L, L = (Icc 1 n).lcm id := ⟨_, rfl⟩
  rw [← hL]
  have hL0 : 0 < L := by
    rw [hL, Nat.pos_iff_ne_zero]; intro h0
    have h1 := Finset.lcm_eq_zero_iff.1 h0
    simp at h1
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL0
  constructor
  · have key : ∀ (f : ℝ[X]) (a b : ℤ), b < a → f.natDegree = n →
        (∀ z : ℤ, ∃ w : ℤ, f.eval (z : ℝ) = w) → f.eval (a : ℝ) ≠ f.eval (b : ℝ) →
        1 / (L : ℝ) ≤ |(f.eval (a : ℝ) - f.eval (b : ℝ)) / ((a : ℝ) - b)| := by
      intro f a b hab hf hint hne
      obtain ⟨m, hm⟩ : ∃ m : ℕ, a = b + m := ⟨(a - b).toNat, by omega⟩
      obtain ⟨W, hW⟩ := lower n L hL f hf hint b m
      have hm0 : (0 : ℝ) < m := by
        have : 0 < m := by omega
        exact_mod_cast this
      have ha : (a : ℝ) = b + m := by rw [hm]; push_cast; ring
      rw [ha] at hne ⊢
      have hW0 : W ≠ 0 := by
        rintro rfl
        rw [Int.cast_zero, mul_zero] at hW
        exact hne (sub_eq_zero.1 ((mul_eq_zero.1 hW).resolve_left hLR.ne'))
      have h1 : (f.eval ((b : ℝ) + m) - f.eval (b : ℝ)) / ((b : ℝ) + m - b) = W / L := by
        rw [add_sub_cancel_left, div_eq_div_iff hm0.ne' hLR.ne']
        linear_combination hW
      rw [h1, abs_div, abs_of_pos hLR]
      apply div_le_div_of_nonneg_right _ hLR.le
      exact_mod_cast Int.one_le_abs hW0
    intro f a b hf hint hne
    rcases lt_trichotomy a b with h | h | h
    · have := key f b a h hf hint hne.symm
      rwa [← neg_sub (f.eval (a : ℝ)), ← neg_sub (a : ℝ), neg_div_neg_eq] at this
    · exact absurd (by rw [h]) hne
    · exact key f a b h hf hint hne
  · intro c hc
    obtain ⟨f, hf, hint, h0, h1⟩ := exists_climb n L hn hL
    have := hc f L 0 hf hint (by push_cast; rw [h0, h1]; norm_num)
    push_cast at this
    rw [h0, h1, sub_zero, sub_zero, abs_of_pos (by positivity)] at this
    exact this

#print axioms tst2009_p3
