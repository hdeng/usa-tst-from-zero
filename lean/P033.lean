import Mathlib

open Finset

/-- Step 1: modulo a prime `6k+1` every `3k`-th power is `-1`, `0` or `1`. -/
lemma vote (k : ℕ) (hk : 0 < k) [Fact (6 * k + 1).Prime] (y : ZMod (6 * k + 1)) :
    ∃ v : ℤ, -1 ≤ v ∧ v ≤ 1 ∧ (v : ZMod (6 * k + 1)) = y ^ (3 * k) := by
  by_cases hy : y = 0
  · exact ⟨0, by norm_num, by norm_num, by rw [hy, zero_pow (by omega)]; simp⟩
  · have h := ZMod.pow_card_sub_one_eq_one hy
    have h2 : (y ^ (3 * k) - 1) * (y ^ (3 * k) + 1) = 0 := by
      have : y ^ (6 * k + 1 - 1) = y ^ (3 * k) * y ^ (3 * k) := by
        rw [← pow_add]; congr 1; omega
      rw [this] at h
      linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact ⟨1, by norm_num, le_rfl, by rw [sub_eq_zero.1 h3]; simp⟩
    · exact ⟨-1, le_rfl, by norm_num, by rw [eq_neg_of_add_eq_zero_left h3]; simp⟩

/-- Step 2: an element of order `k`. -/
lemma exists_h (k : ℕ) (hk : 0 < k) [Fact (6 * k + 1).Prime] :
    ∃ h : ZMod (6 * k + 1), orderOf h = k := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (6 * k + 1))ˣ)
  have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at h1
  refine ⟨((g ^ 6 : (ZMod (6 * k + 1))ˣ) : ZMod (6 * k + 1)), ?_⟩
  rw [orderOf_units, orderOf_pow' _ (by norm_num), h1]
  have h2 : (6 * k + 1 - 1).gcd 6 = 6 := by
    rw [Nat.add_sub_cancel]; exact Nat.gcd_eq_right (dvd_mul_right 6 k)
  rw [h2]; omega

/-- USA TST 2010 Problem 9. There is no positive integer `k` such that `p = 6k + 1` is a prime and
`C(3k, k) ≡ 1 (mod p)`. -/
theorem tst2010_p9 :
    ¬ ∃ k : ℕ, 0 < k ∧ (6 * k + 1).Prime ∧ (3 * k).choose k ≡ 1 [MOD (6 * k + 1)] := by
  rintro ⟨k, hk, hp, hC⟩
  haveI : Fact (6 * k + 1).Prime := ⟨hp⟩
  obtain ⟨h, ho⟩ := exists_h k hk
  have hhk : h ^ k = 1 := by
    have := pow_orderOf_eq_one h
    rwa [ho] at this
  -- step 3
  have hS : ∀ j, ∑ i ∈ range k, (h ^ i) ^ j = if k ∣ j then (k : ZMod (6 * k + 1)) else 0 := by
    intro j
    have h1 : ∀ i, (h ^ i) ^ j = (h ^ j) ^ i := fun i => pow_right_comm h i j
    simp only [h1]
    split_ifs with hd
    · obtain ⟨m, rfl⟩ := hd
      rw [pow_mul, hhk]; simp
    · have h2 := mul_geom_sum (h ^ j) k
      rw [pow_right_comm h j k, hhk, one_pow, sub_self] at h2
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd (by have := orderOf_dvd_of_pow_eq_one (sub_eq_zero.1 h3); rwa [ho] at this) hd
      · exact h3
  -- step 4
  have hA : ∑ i ∈ range k, (h ^ i + 1) ^ (3 * k)
      = k * (2 + 2 * ((3 * k).choose k : ZMod (6 * k + 1))) := by
    have h1 : ∀ i, (h ^ i + 1) ^ (3 * k)
        = ∑ j ∈ range (3 * k + 1), (h ^ i) ^ j * ((3 * k).choose j : ZMod (6 * k + 1)) := by
      intro i; rw [add_pow]; simp
    simp only [h1]
    rw [sum_comm]
    simp only [← sum_mul, hS]
    rw [← sum_subset (s₁ := {0, k, 2 * k, 3 * k})]
    · have e2 : (3 * k).choose (2 * k) = (3 * k).choose k := by
        rw [← Nat.choose_symm (by omega : k ≤ 3 * k)]; congr 1; omega
      rw [sum_insert, sum_insert, sum_insert, sum_singleton, e2]
      · simp; ring
      · simp; omega
      · simp; omega
      · simp; omega
    · intro x hx; simp at hx ⊢; omega
    · intro x hx hx'
      rw [ite_eq_right, zero_mul]
      rintro ⟨m, rfl⟩
      have : m < 4 := by
        have := mem_range.1 hx
        by_contra hm
        nlinarith [Nat.mul_le_mul_left k (not_lt.1 hm)]
      apply hx'
      interval_cases m <;> simp <;> omega
  have hC' : ((3 * k).choose k : ZMod (6 * k + 1)) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 hC
    simpa using this
  -- step 5
  choose v hv1 hv2 hv3 using fun i => vote k hk (h ^ i + 1)
  have hB : ((∑ i ∈ range k, v i : ℤ) : ZMod (6 * k + 1)) = 4 * k := by
    rw [Int.cast_sum, sum_congr rfl (fun i _ => hv3 i), hA, hC']; ring
  have hB1 : ∑ i ∈ range k, v i ≤ k := by
    calc _ ≤ ∑ i ∈ range k, (1 : ℤ) := sum_le_sum fun i _ => hv2 i
      _ = k := by simp
  have hB2 : -(k : ℤ) ≤ ∑ i ∈ range k, v i := by
    calc -(k : ℤ) = ∑ i ∈ range k, (-1 : ℤ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => hv1 i
  -- step 6
  have hd : ((6 * k + 1 : ℕ) : ℤ) ∣ 4 * k - ∑ i ∈ range k, v i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_sub, hB]; push_cast; ring
  have h1 := Int.le_of_dvd (by omega) hd
  push_cast at h1
  omega

#print axioms tst2010_p9
