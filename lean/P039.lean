import Mathlib

open Finset Polynomial

/-- `P` is nice: `P(0) = 1` and the nonzero coefficients alternate between `1` and `-1`: every nonzero
coefficient is `1` or `-1`, and two nonzero coefficients with only zeros between them are opposite. -/
def Nice (P : ℝ[X]) : Prop :=
  P.coeff 0 = 1 ∧ (∀ i, P.coeff i = 0 ∨ P.coeff i = 1 ∨ P.coeff i = -1) ∧
    ∀ i j, i < j → P.coeff i ≠ 0 → P.coeff j ≠ 0 → (∀ k, i < k → k < j → P.coeff k = 0) →
      P.coeff j = -P.coeff i

/-- The running totals of the coefficients. -/
def tot (P : ℝ[X]) (k : ℕ) : ℝ := ∑ i ∈ range (k + 1), P.coeff i

lemma tot_succ (P : ℝ[X]) (k : ℕ) : tot P (k + 1) = tot P k + P.coeff (k + 1) := sum_range_succ _ _

/-- Step 1, first half. -/
lemma nice_tot (P : ℝ[X]) (h : Nice P) (k : ℕ) : tot P k = 0 ∨ tot P k = 1 := by
  obtain ⟨h0, h1, h2⟩ := h
  have key : ∀ k, ∃ i ≤ k, (∀ l, i < l → l ≤ k → P.coeff l = 0) ∧
      ((tot P k = 1 ∧ P.coeff i = 1) ∨ (tot P k = 0 ∧ P.coeff i = -1)) := by
    intro k
    induction k with
    | zero => exact ⟨0, le_rfl, fun l h3 h4 => by omega, Or.inl ⟨by simp [tot, h0], h0⟩⟩
    | succ k ih =>
      obtain ⟨i, hi, hz, ht⟩ := ih
      by_cases hc : P.coeff (k + 1) = 0
      · refine ⟨i, by omega, fun l h3 h4 => ?_, ?_⟩
        · rcases Nat.lt_or_ge k l with h5 | h5
          · rwa [show l = k + 1 by omega]
          · exact hz l h3 h5
        · rwa [tot_succ, hc, add_zero]
      · have hci : P.coeff i ≠ 0 := by rcases ht with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> norm_num
        have := h2 i (k + 1) (by omega) hci hc (fun l h3 h4 => hz l h3 (by omega))
        refine ⟨k + 1, le_rfl, fun l h3 h4 => by omega, ?_⟩
        rw [tot_succ, this]
        rcases ht with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
        · right; constructor <;> norm_num
        · left; constructor <;> norm_num
  obtain ⟨i, _, _, h | h⟩ := key k
  · exact Or.inr h.1
  · exact Or.inl h.1

/-- Step 1, second half. -/
lemma tot_nice (P : ℝ[X]) (h0 : tot P 0 = 1) (h : ∀ k, tot P k = 0 ∨ tot P k = 1) : Nice P := by
  have hc0 : P.coeff 0 = 1 := by simpa [tot] using h0
  have hstep : ∀ i, P.coeff i ≠ 0 → (P.coeff i = 1 ∧ tot P i = 1) ∨ (P.coeff i = -1 ∧ tot P i = 0) := by
    intro i hi
    rcases i with _ | i
    · exact Or.inl ⟨hc0, h0⟩
    · have h1 := tot_succ P i
      rcases h i with h2 | h2 <;> rcases h (i + 1) with h3 | h3 <;> rw [h2, h3] at h1
      · exact absurd (by linarith) hi
      · exact Or.inl ⟨by linarith, h3⟩
      · exact Or.inr ⟨by linarith, h3⟩
      · exact absurd (by linarith) hi
  refine ⟨hc0, fun i => ?_, fun i j hij hi hj hz => ?_⟩
  · by_cases hi : P.coeff i = 0
    · exact Or.inl hi
    · rcases hstep i hi with h1 | h1
      · exact Or.inr (Or.inl h1.1)
      · exact Or.inr (Or.inr h1.1)
  · have hconst : ∀ l, i + l < j → tot P (i + l) = tot P i := by
      intro l
      induction l with
      | zero => intro _; rfl
      | succ l ih =>
        intro hl
        rw [← add_assoc, tot_succ, ih (by omega), hz _ (by omega) (by omega), add_zero]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h1 := hconst (j' - i) (by omega)
    rw [show i + (j' - i) = j' by omega] at h1
    have h2 := tot_succ P j'
    rcases hstep i hi with h3 | h3 <;> rcases hstep _ hj with h4 | h4 <;>
      rw [h3.1, h4.1] <;> rw [h1, h3.2, h4.2, h4.1] at h2 <;> norm_num at h2 <;> norm_num

/-- USA TST 2011 Problem 6. If `P` is nice and `m, n` are relatively prime positive integers, then
`Q(x) = P(x^n) (x^(mn) - 1)(x - 1) / ((x^m - 1)(x^n - 1))` is a nice polynomial. The quotient is
described by `Q * ((x^m - 1)(x^n - 1)) = P(x^n) (x^(mn) - 1)(x - 1)`, which determines `Q`. -/
theorem tst2011_p6 (P : ℝ[X]) (hP : Nice P) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hmn : Nat.Coprime m n) :
    ∃ Q : ℝ[X], Q * ((X ^ m - 1) * (X ^ n - 1)) = P.comp (X ^ n) * (X ^ (m * n) - 1) * (X - 1) ∧
      (∀ Q' : ℝ[X], Q' * ((X ^ m - 1) * (X ^ n - 1)) = P.comp (X ^ n) * (X ^ (m * n) - 1) * (X - 1) →
        Q' = Q) ∧ Nice Q := by
  classical
  -- the pattern of running totals of `Q`
  let T : ℕ → ℝ := fun k => ∑ j ∈ range n, if j * m ≤ k ∧ n ∣ k - j * m then tot P ((k - j * m) / n) else 0
  -- steps 5 and 6
  have huniq : ∀ k i j, i < n → j < n → i * m ≤ k → j * m ≤ k → n ∣ k - i * m → n ∣ k - j * m → i = j := by
    have aux : ∀ k i j, i ≤ j → j < n → j * m ≤ k → n ∣ k - i * m → n ∣ k - j * m → i = j := by
      intro k i j hij hj h1 h2 h3
      have h4 := Nat.dvd_sub h2 h3
      have h5 : i * m ≤ j * m := Nat.mul_le_mul_right m hij
      rw [show k - i * m - (k - j * m) = j * m - i * m by omega, ← Nat.sub_mul] at h4
      have h6 := hmn.symm.dvd_of_dvd_mul_right h4
      have h7 := Nat.eq_zero_of_dvd_of_lt h6 (by omega)
      omega
    intro k i j hi hj h1 h2 h3 h4
    rcases le_total i j with h | h
    · exact aux k i j h hj h2 h3 h4
    · exact (aux k j i h hi h1 h4 h3).symm
  have hTval : ∀ k j, j < n → j * m ≤ k → n ∣ k - j * m → T k = tot P ((k - j * m) / n) := by
    intro k j hj h1 h2
    have := sum_eq_single_of_mem (f := fun j => if j * m ≤ k ∧ n ∣ k - j * m then tot P ((k - j * m) / n) else 0)
      j (mem_range.2 hj) (fun i hi hij => by
        rw [ite_eq_right]
        rintro ⟨h3, h4⟩
        exact hij (huniq k i j (mem_range.1 hi) hj h3 h1 h4 h2))
    rw [ite_eq_left ⟨h1, h2⟩] at this
    exact this
  have hT01 : ∀ k, T k = 0 ∨ T k = 1 := by
    intro k
    by_cases h : ∃ j, j < n ∧ j * m ≤ k ∧ n ∣ k - j * m
    · obtain ⟨j, h1, h2, h3⟩ := h
      rw [hTval k j h1 h2 h3]; exact nice_tot P hP _
    · left
      apply sum_eq_zero
      intro j hj
      rw [ite_eq_right]
      exact fun h' => h ⟨j, mem_range.1 hj, h'⟩
  have hT0 : T 0 = 1 := by
    rw [hTval 0 0 hn (by simp) (by simp)]; simpa [tot] using hP.1
  -- step 7: the totals are eventually constant
  set d := P.natDegree with hd
  have htot : ∀ k, d ≤ k → tot P k = tot P d := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [tot_succ, ih, coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
  have hTc : ∀ k, n * m + n * d ≤ k → T k = tot P d := by
    intro k hk
    obtain ⟨j, hj, hjk⟩ : ∃ j < n, j * m ≡ k [MOD n] := by
      obtain ⟨x, hx⟩ := Nat.exists_mul_mod_eq_of_coprime k hmn hn.ne'
      refine ⟨x % n, Nat.mod_lt _ hn, ?_⟩
      have h1 : m * x ≡ k [MOD n] := by rw [Nat.ModEq, hx.2]
      calc x % n * m ≡ x * m [MOD n] := (Nat.mod_modEq x n).mul_right m
        _ = m * x := mul_comm _ _
        _ ≡ k [MOD n] := h1
    have h1 : j * m ≤ n * m := Nat.mul_le_mul_right m hj.le
    have h2 : j * m ≤ k := by omega
    rw [hTval k j hj h2 ((Nat.modEq_iff_dvd' h2).1 hjk)]
    apply htot
    rw [Nat.le_div_iff_mul_le hn, mul_comm]; omega
  -- the polynomial `Q`
  let S : PowerSeries ℝ := PowerSeries.mk (tot P)
  let TT : PowerSeries ℝ := PowerSeries.mk T
  have hS : S * (1 - PowerSeries.X) = (P : PowerSeries ℝ) := by
    ext k
    rw [mul_sub, mul_one, map_sub, coeff_coe]
    rcases k with _ | k
    · simp [S, tot]
    · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk, tot_succ]; ring
  have hTT : TT = S.expand n hn.ne' * ∑ j ∈ range n, PowerSeries.X ^ (j * m) := by
    ext k
    rw [PowerSeries.coeff_mk, mul_sum, map_sum]
    apply sum_congr rfl
    intro j _
    rw [PowerSeries.coeff_mul_X_pow']
    by_cases h1 : j * m ≤ k
    · rw [ite_eq_left h1, PowerSeries.coeff_expand]
      simp only [h1, true_and, S, PowerSeries.coeff_mk]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
  let D := n * m + n * d + 1
  let Q : ℝ[X] := PowerSeries.trunc D (TT * (1 - PowerSeries.X))
  have hQc : ∀ k, (TT * (1 - PowerSeries.X)).coeff (k + 1) = T (k + 1) - T k := by
    intro k
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hQ : (Q : PowerSeries ℝ) = TT * (1 - PowerSeries.X) := by
    ext k
    rw [coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with h
    · rfl
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hQc, hTc _ (by omega), hTc _ (by omega), sub_self]
  have hQtot : ∀ k, tot Q k = T k := by
    intro k
    induction k with
    | zero =>
      have : Q.coeff 0 = T 0 := by
        rw [← coeff_coe, hQ, mul_sub, mul_one, map_sub]
        simp [TT]
      simpa [tot] using this
    | succ k ih =>
      rw [tot_succ, ih, ← coeff_coe, hQ, hQc]; ring
  -- step 3
  have hexp : ((P.comp (X ^ n) : ℝ[X]) : PowerSeries ℝ) = S.expand n hn.ne' * (1 - PowerSeries.X ^ n) := by
    have h1 : ((P.comp (X ^ n) : ℝ[X]) : PowerSeries ℝ) = (P : PowerSeries ℝ).expand n hn.ne' := by
      rw [← expand_eq_comp_X_pow]
      ext k
      rw [coeff_coe, coeff_expand hn, PowerSeries.coeff_expand, coeff_coe]
    rw [h1, ← hS, map_mul, map_sub, map_one, PowerSeries.expand_X]
  have hgeom : (∑ j ∈ range n, (PowerSeries.X : PowerSeries ℝ) ^ (j * m)) * (PowerSeries.X ^ m - 1)
      = PowerSeries.X ^ (m * n) - 1 := by
    have := geom_sum_mul ((PowerSeries.X : PowerSeries ℝ) ^ m) n
    rw [← pow_mul] at this
    rw [← this]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [← pow_mul, mul_comm]
  have hEq : Q * ((X ^ m - 1) * (X ^ n - 1)) = P.comp (X ^ n) * (X ^ (m * n) - 1) * (X - 1) := by
    apply Polynomial.coe_injective ℝ
    simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_one]
    rw [hQ, hexp, hTT, ← hgeom]
    ring
  refine ⟨Q, hEq, fun Q' hQ' => ?_, ?_⟩
  · have hne : ((X ^ m - 1) * (X ^ n - 1) : ℝ[X]) ≠ 0 :=
      mul_ne_zero (X_pow_sub_C_ne_zero hm (1 : ℝ)) (X_pow_sub_C_ne_zero hn (1 : ℝ))
    exact mul_right_cancel₀ hne (hQ'.trans hEq.symm)
  · apply tot_nice
    · rw [hQtot, hT0]
    · intro k; rw [hQtot]; exact hT01 k

#print axioms tst2011_p6
