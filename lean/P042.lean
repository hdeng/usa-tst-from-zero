import Mathlib

open Finset Polynomial

/-- The number of sets beats the number of fingerprints. -/
lemma count (k : ℕ) (hk : 2 ≤ k) : ∃ N, ∏ j : Fin (k + 1), ((k ^ 2) * N ^ (j : ℕ) + 1) < N.choose (k ^ 2) := by
  set s := k ^ 2 with hs
  have hs4 : 4 ≤ s := by rw [hs]; nlinarith
  -- a large parameter
  set K := 2 ^ s * s.factorial * (2 * s) ^ (k + 1) with hK
  have hKpos : 0 < K := by positivity
  set N := 2 * s + K + 1 with hN
  refine ⟨N, ?_⟩
  have hN1 : 1 ≤ N := by omega
  -- upper bound for the number of fingerprints
  have h1 : ∏ j : Fin (k + 1), (s * N ^ (j : ℕ) + 1) ≤ (2 * s) ^ (k + 1) * N ^ (∑ j : Fin (k + 1), (j : ℕ)) := by
    calc ∏ j : Fin (k + 1), (s * N ^ (j : ℕ) + 1)
        ≤ ∏ j : Fin (k + 1), (2 * s) * N ^ (j : ℕ) := by
          apply prod_le_prod' 
          intro j _
          have : 1 ≤ N ^ (j : ℕ) := Nat.one_le_pow _ _ hN1
          nlinarith
      _ = _ := by rw [prod_mul_distrib, prod_pow_eq_pow_sum]; simp
  have h2 : (∑ j : Fin (k + 1), (j : ℕ)) + 1 ≤ s := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i)]
    have := sum_range_id_mul_two (k + 1)
    rw [Nat.add_sub_cancel] at this
    nlinarith
  -- lower bound for the number of sets
  have h3 : N ^ s ≤ 2 ^ s * (s.factorial * N.choose s) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    calc N ^ s ≤ (2 * (N + 1 - s)) ^ s := Nat.pow_le_pow_left (by omega) s
      _ = 2 ^ s * (N + 1 - s) ^ s := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial N s)
  have h4 : K * N ^ (∑ j : Fin (k + 1), (j : ℕ)) < N ^ s := by
    calc K * N ^ (∑ j : Fin (k + 1), (j : ℕ)) < N * N ^ (∑ j : Fin (k + 1), (j : ℕ)) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = N ^ ((∑ j : Fin (k + 1), (j : ℕ)) + 1) := by rw [pow_succ]; ring
      _ ≤ N ^ s := Nat.pow_le_pow_right hN1 h2
  have h5 : (2 ^ s * s.factorial) * ((2 * s) ^ (k + 1) * N ^ (∑ j : Fin (k + 1), (j : ℕ)))
      < (2 ^ s * s.factorial) * N.choose s := by
    calc _ = K * N ^ (∑ j : Fin (k + 1), (j : ℕ)) := by rw [hK]; ring
      _ < N ^ s := h4
      _ ≤ _ := by rw [mul_assoc]; exact h3
  exact lt_of_le_of_lt h1 (Nat.lt_of_mul_lt_mul_left h5)

/-- Two different sets with `k ^ 2` elements and equal sums of `C(a, j)` for all `j ≤ k`. -/
lemma same_fingerprint (k : ℕ) (hk : 2 ≤ k) : ∃ A B : Finset ℕ, A ≠ B ∧ A.card = k ^ 2 ∧ B.card = k ^ 2 ∧
    (∀ a ∈ A, 0 < a) ∧ (∀ b ∈ B, 0 < b) ∧
    ∀ j ≤ k, ∑ a ∈ A, a.choose j = ∑ b ∈ B, b.choose j := by
  obtain ⟨N, hN⟩ := count k hk
  let f : Finset ℕ → (Fin (k + 1) → ℕ) := fun A j => ∑ a ∈ A, a.choose j
  have hc : (Fintype.piFinset fun j : Fin (k + 1) => range ((k ^ 2) * N ^ (j : ℕ) + 1)).card
      < (powersetCard (k ^ 2) (Icc 1 N)).card := by
    rw [Fintype.card_piFinset, card_powersetCard]
    simpa using hN
  obtain ⟨A, hA, B, hB, hne, hf⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc (f := f) (by
    intro A hA
    have hA := mem_powersetCard.1 (mem_coe.1 hA)
    apply mem_coe.2
    rw [Fintype.mem_piFinset]
    intro j
    rw [mem_range, Nat.lt_succ_iff]
    calc f A j ≤ ∑ a ∈ A, N ^ (j : ℕ) := by
          apply sum_le_sum
          intro a ha
          exact (Nat.choose_le_pow a j).trans (Nat.pow_le_pow_left (mem_Icc.1 (hA.1 ha)).2 _)
      _ = k ^ 2 * N ^ (j : ℕ) := by rw [sum_const, hA.2, smul_eq_mul])
  have hA := mem_powersetCard.1 hA
  have hB := mem_powersetCard.1 hB
  refine ⟨A, B, hne, hA.2, hB.2, fun a ha => (mem_Icc.1 (hA.1 ha)).1,
    fun b hb => (mem_Icc.1 (hB.1 hb)).1, fun j hj => ?_⟩
  exact congrFun hf ⟨j, by omega⟩

/-- The statement for a general exponent `k ≥ 2`. -/
lemma general (k : ℕ) (hk : 2 ≤ k) : ∃ A B : Finset ℕ, A ≠ B ∧ A.card ≤ k ^ 2 ∧ B.card ≤ k ^ 2 ∧
    (∀ a ∈ A, 0 < a) ∧ (∀ b ∈ B, 0 < b) ∧
    ∀ x : ℝ, 0 < x → x < 1 → |∑ a ∈ A, x ^ a - ∑ b ∈ B, x ^ b| < (1 - x) ^ k := by
  obtain ⟨A, B, hne, hAc, hBc, hA0, hB0, hAB⟩ := same_fingerprint k hk
  -- step 4: the factor (1 - x) ^ (k + 1)
  let D : ℝ[X] := ∑ a ∈ A, (X + 1) ^ a - ∑ b ∈ B, (X + 1) ^ b
  obtain ⟨R, hR⟩ : (X : ℝ[X]) ^ (k + 1) ∣ D := by
    rw [X_pow_dvd_iff]
    intro j hj
    simp only [D, coeff_sub, finsetSum_coeff, coeff_X_add_one_pow]
    rw [sub_eq_zero]
    exact_mod_cast hAB j (by omega)
  have hDx : ∀ x : ℝ, ∑ a ∈ A, x ^ a - ∑ b ∈ B, x ^ b = (x - 1) ^ (k + 1) * R.eval (x - 1) := by
    intro x
    have := congrArg (eval (x - 1)) hR
    simpa [D, eval_finsetSum] using this
  -- step 5: a bound for the cofactor
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun x => R.eval (x - 1)) (by fun_prop)
  obtain ⟨T, hT⟩ := exists_nat_ge M
  -- step 7: the shift
  have hsh : ∀ S : Finset ℕ, ∀ x : ℝ, ∑ a ∈ S.map (addRightEmbedding T), x ^ a = x ^ T * ∑ a ∈ S, x ^ a := by
    intro S x
    rw [sum_map, mul_sum]
    exact sum_congr rfl fun a _ => by rw [addRightEmbedding_apply, pow_add, mul_comm]
  refine ⟨A.map (addRightEmbedding T), B.map (addRightEmbedding T), fun h => hne (map_injective _ h),
    by rw [card_map, hAc], by rw [card_map, hBc], ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
    have := hA0 b hb
    simp only [addRightEmbedding_apply]; omega
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
    have := hB0 b hb
    simp only [addRightEmbedding_apply]; omega
  · intro x hx0 hx1
    rw [hsh, hsh, ← mul_sub, hDx, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hx0,
      abs_of_neg (by linarith : x - 1 < 0), neg_sub]
    have h1 := hM x ⟨hx0.le, hx1.le⟩
    rw [Real.norm_eq_abs] at h1
    have hy : 0 < 1 - x := by linarith
    -- step 6
    have h2 : (T + 1 : ℝ) * x ^ T * (1 - x) < 1 := by
      have h3 : (T + 1 : ℝ) * x ^ T ≤ ∑ i ∈ range (T + 1), x ^ i := by
        calc (T + 1 : ℝ) * x ^ T = ∑ i ∈ range (T + 1), x ^ T := by simp
          _ ≤ _ := sum_le_sum fun i hi =>
            pow_le_pow_of_le_one hx0.le hx1.le (Nat.lt_succ_iff.1 (mem_range.1 hi))
      have h4 := geom_sum_mul_neg x (T + 1)
      have h5 : 0 < x ^ (T + 1) := by positivity
      nlinarith
    have hxT : 0 < x ^ T := by positivity
    have h6 : x ^ T * (1 - x) * |R.eval (x - 1)| < 1 := by
      have h7 : |R.eval (x - 1)| ≤ T + 1 := by linarith
      have h8 : 0 < x ^ T * (1 - x) := by positivity
      nlinarith
    have h9 : 0 < (1 - x) ^ k := by positivity
    rw [pow_succ]
    nlinarith

/-- USA TST 2011 Problem 9. Yes: there are two different sets `A`, `B`, each of at most `2011^2`
positive integers, with `|∑_{a ∈ A} x^a - ∑_{b ∈ B} x^b| < (1 - x)^2011` for all `0 < x < 1`. -/
theorem tst2011_p9 : ∃ A B : Finset ℕ, A ≠ B ∧ A.card ≤ 2011 ^ 2 ∧ B.card ≤ 2011 ^ 2 ∧
    (∀ a ∈ A, 0 < a) ∧ (∀ b ∈ B, 0 < b) ∧
    ∀ x : ℝ, 0 < x → x < 1 → |∑ a ∈ A, x ^ a - ∑ b ∈ B, x ^ b| < (1 - x) ^ 2011 :=
  general 2011 (by norm_num)

#print axioms tst2011_p9
