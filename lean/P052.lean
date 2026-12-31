import Mathlib

/-- Cubing can be undone modulo `503`: `t ^ 1005 = t`. -/
lemma undo_cube (y z : ℤ) (h : (503 : ℤ) ∣ y ^ 3 + z ^ 3) : (503 : ℤ) ∣ y + z := by
  haveI : Fact (Nat.Prime 503) := ⟨by norm_num⟩
  have key : ∀ t : ZMod 503, (t ^ 3) ^ 335 = t := by
    intro t
    have h1 : t ^ 503 = t := ZMod.pow_card t
    calc (t ^ 3) ^ 335 = t ^ 503 * t ^ 502 := by rw [← pow_mul, ← pow_add]
      _ = t * t ^ 502 := by rw [h1]
      _ = t ^ 503 := by rw [← pow_succ']
      _ = t := h1
  have h2 : ((y ^ 3 + z ^ 3 : ℤ) : ZMod 503) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h
  push_cast at h2
  have h3 : (y : ZMod 503) ^ 3 = (-(z : ZMod 503)) ^ 3 := by linear_combination h2
  have h4 : (y : ZMod 503) = -z := by rw [← key y, h3, key]
  have h5 : ((y + z : ℤ) : ZMod 503) = 0 := by push_cast; rw [h4]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h5
  exact_mod_cast h5

/-- USA TST 2013 Problem 2. The only triple of positive integers `x ≤ y ≤ z` with
`x³(y³ + z³) = 2012(xyz + 2)` is `(2, 251, 252)`. -/
theorem tst2013_p2 (x y z : ℤ) :
    (0 < x ∧ 0 < y ∧ 0 < z ∧ x ≤ y ∧ y ≤ z ∧
      x ^ 3 * (y ^ 3 + z ^ 3) = 2012 * (x * y * z + 2)) ↔ (x, y, z) = (2, 251, 252) := by
  rw [Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy, hz, hxy, hyz, h⟩
    have h503 : Prime (503 : ℤ) := by
      have : Nat.Prime 503 := by norm_num
      exact_mod_cast Nat.prime_iff_prime_int.1 this
    -- step 1: `x ∣ 4024`
    have hd : x ∣ 4024 :=
      ⟨x ^ 2 * (y ^ 3 + z ^ 3) - 2012 * y * z, by linear_combination -h⟩
    -- step 2: `503 ∤ x`
    have hn503 : ¬ (503 : ℤ) ∣ x := by
      rintro ⟨t, rfl⟩
      have : (503 : ℤ) ∣ 8 :=
        ⟨503 * t ^ 3 * (y ^ 3 + z ^ 3) - 4 * t * y * z, by
          have := h
          have h2 : (503 : ℤ) * 8 = 503 * (503 * (503 * t ^ 3 * (y ^ 3 + z ^ 3) - 4 * t * y * z)) := by
            linear_combination -h
          exact mul_left_cancel₀ (by norm_num) h2⟩
      norm_num at this
    -- step 3: `4 ∤ x`
    have hn4 : ¬ (4 : ℤ) ∣ x := by
      rintro ⟨t, rfl⟩
      have h2 : (8 : ℤ) * (8 * t ^ 3 * (y ^ 3 + z ^ 3)) = 8 * (503 * (2 * (t * y * z) + 1)) := by
        linear_combination h
      have h3 := mul_left_cancel₀ (by norm_num) h2
      generalize t ^ 3 * (y ^ 3 + z ^ 3) = A at *
      have h4 : 8 * t ^ 3 * (y ^ 3 + z ^ 3) = 2 * (4 * (t ^ 3 * (y ^ 3 + z ^ 3))) := by ring
      omega
    have hx12 : x = 1 ∨ x = 2 := by
      have hcop : IsCoprime (503 : ℤ) x := (Prime.coprime_iff_not_dvd h503).2 hn503
      have h8 : x ∣ 8 := by
        have hd' : x ∣ 503 * 8 := by norm_num; exact hd
        exact hcop.symm.dvd_of_dvd_mul_left hd'
      have hle := Int.le_of_dvd (by norm_num) h8
      interval_cases x <;> simp_all
    -- step 4: `503 ∣ y + z`
    have hyz1 : y + z - 1 ≤ y * z := by nlinarith
    rcases hx12 with rfl | rfl
    · have h1 : y ^ 3 + z ^ 3 = 2012 * (y * z + 2) := by linear_combination h
      obtain ⟨k, hk⟩ := undo_cube y z ⟨4 * (y * z + 2), by linear_combination h1⟩
      have hk0 : 0 < k := by nlinarith
      have h2 : k * ((z - y) ^ 2 + y * z) = 4 * (y * z + 2) := by
        have : (503 : ℤ) * (k * ((z - y) ^ 2 + y * z)) = 503 * (4 * (y * z + 2)) := by
          linear_combination h1 - ((z - y) ^ 2 + y * z) * hk
        exact mul_left_cancel₀ (by norm_num) this
      exfalso
      have hq := sq_nonneg (z - y)
      have hk5 : k < 5 := by
        by_contra hge
        push_neg at hge
        nlinarith [mul_nonneg hk0.le hq, mul_nonneg (by linarith : 0 ≤ k - 5) (by nlinarith : 0 ≤ y * z)]
      have heven : k % 2 = 0 := by
        have e1 : (y ^ 3 + z ^ 3) % 2 = 0 := by omega
        have e2 : (y + z) % 2 = 0 := by
          have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
          have hz2 : z % 2 = 0 ∨ z % 2 = 1 := by omega
          rcases hy2 with a | a <;> rcases hz2 with b | b <;>
            simp [pow_succ, Int.add_emod, Int.mul_emod, a, b] at e1 ⊢
        omega
      have hk24 : k = 2 ∨ k = 4 := by omega
      rcases hk24 with rfl | rfl
      · have h3 : 5 * (y * z) = 1012032 := by nlinarith
        omega
      · have h3 : (z - y) ^ 2 = 2 := by linarith
        have h4 : z - y < 2 := by nlinarith
        have h5 : 0 ≤ z - y := by linarith
        generalize z - y = w at *
        interval_cases w <;> omega
    · have h1 : y ^ 3 + z ^ 3 = 503 * (y * z + 1) := by linarith
      obtain ⟨k, hk⟩ := undo_cube y z ⟨y * z + 1, h1⟩
      have hk0 : 0 < k := by nlinarith
      have h2 : k * ((z - y) ^ 2 + y * z) = y * z + 1 := by
        have : (503 : ℤ) * (k * ((z - y) ^ 2 + y * z)) = 503 * (y * z + 1) := by
          linear_combination h1 - ((z - y) ^ 2 + y * z) * hk
        exact mul_left_cancel₀ (by norm_num) this
      have hq := sq_nonneg (z - y)
      have hk1 : k = 1 := by
        by_contra hne
        have hge : 2 ≤ k := by omega
        nlinarith [mul_nonneg hk0.le hq, mul_nonneg (by linarith : 0 ≤ k - 2) (by nlinarith : 0 ≤ y * z)]
      subst hk1
      have h3 : (z - y) ^ 2 = 1 := by linarith
      have h4 : z - y < 2 := by nlinarith
      have h5 : 0 ≤ z - y := by linarith
      have h6 : z - y = 1 := by
        rcases (by omega : z - y = 0 ∨ z - y = 1) with h | h
        · rw [h] at h3; norm_num at h3
        · exact h
      refine ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

#print axioms tst2013_p2
