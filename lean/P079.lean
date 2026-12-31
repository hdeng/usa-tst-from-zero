import Mathlib

open Polynomial

/-- `W = Q' P - Q P'`. -/
noncomputable def Wr (P Q : ℝ[X]) : ℝ[X] := derivative Q * P - Q * derivative P

/-- Step 2: a square root of a member divides `W`. -/
lemma root_dvd (P Q R : ℝ[X]) (l : ℝ) (h : P + C l * Q = R ^ 2) : R ∣ Wr P Q := by
  have h2 : derivative P + C l * derivative Q = 2 * R * derivative R := by
    have := congrArg derivative h
    rw [derivative_add, derivative_C_mul, derivative_sq] at this
    rw [this, show (C (2 : ℝ) : ℝ[X]) = 2 from map_ofNat C 2]
  refine ⟨derivative Q * R - 2 * Q * derivative R, ?_⟩
  rw [Wr]
  linear_combination derivative Q * h - Q * h2

/-- Step 3: roots for different parameters are coprime. -/
lemma root_coprime (P Q R S : ℝ[X]) (l m : ℝ) (hPQ : IsCoprime P Q) (hlm : l ≠ m)
    (h1 : P + C l * Q = R ^ 2) (h2 : P + C m * Q = S ^ 2) : IsCoprime R S := by
  have hne : l - m ≠ 0 := sub_ne_zero.2 hlm
  obtain ⟨A, B, hAB⟩ := hPQ
  have hC : C (l - m)⁻¹ * (C l - C m) = (1 : ℝ[X]) := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ hne, C_1]
  -- `Q` and `P` are combinations of `R²` and `S²`
  have hQ : Q = C (l - m)⁻¹ * (R ^ 2 - S ^ 2) := by
    rw [← h1, ← h2]; linear_combination (-Q) * hC
  have hP : P = R ^ 2 - C l * Q := by rw [← h1]; ring
  have h3 : IsCoprime (R ^ 2) (S ^ 2) := by
    refine ⟨A - A * C l * C (l - m)⁻¹ + B * C (l - m)⁻¹, A * C l * C (l - m)⁻¹ - B * C (l - m)⁻¹, ?_⟩
    rw [← hAB]
    conv_rhs => rw [hP]
    linear_combination (A * C l - B) * hQ
  exact (IsCoprime.pow_iff two_pos two_pos).1 h3

/-- The degree count, for a pair with `deg P < deg Q` or `deg Q < deg P`. -/
lemma no_four (P Q : ℝ[X]) (hPQ : IsCoprime P Q)
    (hW : Wr P Q ≠ 0) (hdeg : P.natDegree ≠ Q.natDegree) (l : Fin 4 → ℝ)
    (hl : Function.Injective l) (R : Fin 4 → ℝ[X]) (hR : ∀ i, P + C (l i) * Q = R i ^ 2) :
    False := by
  set d := max P.natDegree Q.natDegree with hd
  set e := min P.natDegree Q.natDegree with he
  have hprod : ∏ i, R i ∣ Wr P Q := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact root_coprime P Q (R i) (R j) (l i) (l j) hPQ (fun h => hij (hl h)) (hR i) (hR j)
    · intro i _; exact root_dvd P Q (R i) (l i) (hR i)
  have hR0 : ∀ i, R i ≠ 0 := by
    intro i h
    apply hW
    have := root_dvd P Q (R i) (l i) (hR i)
    rwa [h, zero_dvd_iff] at this
  have hsum : ∑ i, (R i).natDegree ≤ (Wr P Q).natDegree := by
    rw [← natDegree_prod _ _ (fun i _ => hR0 i)]
    exact natDegree_le_of_dvd hprod hW
  -- step 6
  have hWdeg : (Wr P Q).natDegree + 1 ≤ d + e := by
    have h1 : P.natDegree + Q.natDegree = d + e := by rw [hd, he]; omega
    have hpos : 0 < P.natDegree + Q.natDegree := by omega
    have h2 : (derivative Q * P).natDegree ≤ P.natDegree + Q.natDegree - 1 := by
      by_cases hq : Q.natDegree = 0
      · rw [derivative_of_natDegree_zero hq]; simp
      · have := natDegree_mul_le (p := derivative Q) (q := P)
        have := natDegree_derivative_lt hq
        omega
    have h3 : (Q * derivative P).natDegree ≤ P.natDegree + Q.natDegree - 1 := by
      by_cases hq : P.natDegree = 0
      · rw [derivative_of_natDegree_zero hq]; simp
      · have := natDegree_mul_le (p := Q) (q := derivative P)
        have := natDegree_derivative_lt hq
        omega
    have h4 := natDegree_sub_le_of_le h2 h3
    rw [max_self] at h4
    rw [Wr]; omega
  -- step 7: a member with a nonzero parameter has degree `d`
  have hlow : ∀ i, e ≤ 2 * (R i).natDegree := by
    intro i
    rw [← natDegree_pow, ← hR i]
    by_cases h0 : l i = 0
    · rw [h0]; simp [he]
    · have hc : (C (l i) * Q).natDegree = Q.natDegree := natDegree_C_mul h0
      rcases Nat.lt_or_gt_of_ne hdeg with h | h
      · rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hc]; exact h), hc]; omega
      · rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hc]; exact h)]; omega
  have hhigh : ∀ i, l i ≠ 0 → d ≤ 2 * (R i).natDegree := by
    intro i h0
    rw [← natDegree_pow, ← hR i]
    have hc : (C (l i) * Q).natDegree = Q.natDegree := natDegree_C_mul h0
    rcases Nat.lt_or_gt_of_ne hdeg with h | h
    · rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hc]; exact h), hc]; omega
    · rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hc]; exact h)]; omega
  have hed : e < d := by omega
  -- at most one parameter is zero
  rw [Fin.sum_univ_four] at hsum
  have k0 := hlow 0; have k1 := hlow 1; have k2 := hlow 2; have k3 := hlow 3
  have m0 := hhigh 0; have m1 := hhigh 1; have m2 := hhigh 2; have m3 := hhigh 3
  have hz : ∀ i j, i ≠ j → l i = 0 → l j ≠ 0 := fun i j hij h1 h2 => hij (hl (h1.trans h2.symm))
  by_cases z0 : l 0 = 0
  · have := m1 (hz 0 1 (by decide) z0); have := m2 (hz 0 2 (by decide) z0)
    have := m3 (hz 0 3 (by decide) z0); omega
  · have := m0 z0
    by_cases z1 : l 1 = 0
    · have := m2 (hz 1 2 (by decide) z1); have := m3 (hz 1 3 (by decide) z1); omega
    · have := m1 z1
      by_cases z2 : l 2 = 0
      · have := m3 (hz 2 3 (by decide) z2); omega
      · have := m2 z2; omega

/-- USA TST 2017 Problem 3. Let `P, Q` be relatively prime nonconstant real polynomials. Then there
are at most three real numbers `l` such that `P + l Q` is the square of a real polynomial. -/
theorem tst2017_p3 (P Q : ℝ[X]) (hPQ : IsCoprime P Q) (hP : 0 < P.natDegree)
    (hQ : 0 < Q.natDegree) :
    {l : ℝ | ∃ R : ℝ[X], P + C l * Q = R ^ 2}.encard ≤ 3 := by
  by_contra hlt
  have h4 : (4 : ℕ∞) ≤ {l : ℝ | ∃ R : ℝ[X], P + C l * Q = R ^ 2}.encard := by
    have := Order.add_one_le_of_lt (not_le.1 hlt)
    exact this
  obtain ⟨T, hT, hTc⟩ := Set.exists_subset_encard_eq h4
  have hTfin : T.Finite := Set.finite_of_encard_eq_coe (k := 4) hTc
  have hcard : hTfin.toFinset.card = 4 := by
    have := hTfin.encard_eq_coe_toFinset_card
    rw [hTc] at this
    exact_mod_cast this.symm
  let l : Fin 4 → ℝ := fun i => hTfin.toFinset.orderEmbOfFin hcard i
  have hlinj : Function.Injective l := (hTfin.toFinset.orderEmbOfFin hcard).injective
  have hmem : ∀ i, ∃ R : ℝ[X], P + C (l i) * Q = R ^ 2 := fun i =>
    hT (hTfin.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ hcard i))
  choose R hR using hmem
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  -- step 1
  have hW : Wr P Q ≠ 0 := by
    intro h
    have h1 : Q ∣ derivative Q := by
      have h0 : Q ∣ derivative Q * P := ⟨derivative P, sub_eq_zero.1 h⟩
      exact hPQ.symm.dvd_of_dvd_mul_right h0
    have h2 : derivative Q ≠ 0 := by
      intro h0
      have := natDegree_eq_zero_of_derivative_eq_zero h0
      omega
    have := natDegree_le_of_dvd h1 h2
    have := natDegree_derivative_lt hQ.ne'
    omega
  by_cases hdeg : P.natDegree = Q.natDegree
  · -- step 5: cancel the leading terms
    set c := -(P.leadingCoeff / Q.leadingCoeff) with hc
    have hlc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hQ0
    have hP'0 : P + C c * Q ≠ 0 := by
      intro h
      have h1 : Q ∣ P := ⟨-C c, by linear_combination h⟩
      have h2 := hPQ.isUnit_of_dvd' h1 dvd_rfl
      have := natDegree_eq_zero_of_isUnit h2
      omega
    have hlt' : (P + C c * Q).natDegree < Q.natDegree := by
      have hle : (P + C c * Q).natDegree ≤ Q.natDegree :=
        natDegree_add_le_of_degree_le hdeg.le (natDegree_C_mul_le _ _)
      refine lt_of_le_of_ne hle (fun h => ?_)
      have h1 : (P + C c * Q).coeff Q.natDegree = 0 := by
        rw [coeff_add, coeff_C_mul, ← hdeg]
        change P.leadingCoeff + c * Q.coeff P.natDegree = 0
        rw [hdeg]
        change P.leadingCoeff + c * Q.leadingCoeff = 0
        rw [hc]; field_simp; ring
      rw [← h] at h1
      exact hP'0 (leadingCoeff_eq_zero.1 h1)
    refine no_four (P + C c * Q) Q ?_ ?_ hlt'.ne (fun i => l i - c) ?_ R ?_
    · exact (IsCoprime.add_mul_right_left_iff).2 hPQ
    · have : Wr (P + C c * Q) Q = Wr P Q := by
        rw [Wr, Wr, derivative_add, derivative_C_mul]; ring
      rwa [this]
    · intro i j h; exact hlinj (sub_left_injective h)
    · intro i; rw [← hR i, C_sub]; ring
  · exact no_four P Q hPQ hW hdeg l hlinj R hR

#print axioms tst2017_p3
