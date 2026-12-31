import Mathlib

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- Step 4: the values of a monic polynomial of degree `p - 1` add up to `-1`. -/
lemma sum_monic (P : (ZMod p)[X]) (hP : P.Monic) (hd : P.natDegree = p - 1) :
    ∑ x : ZMod p, P.eval x = -1 := by
  have hp := (Fact.out : p.Prime).two_le
  simp only [eval_eq_sum_range]
  rw [sum_comm, sum_range_succ, hd]
  have h1 : ∀ m ∈ range (p - 1), ∑ x : ZMod p, P.coeff m * x ^ m = 0 := by
    intro m hm
    rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one, mul_zero]
    rw [ZMod.card]; exact mem_range.1 hm
  rw [sum_congr rfl h1]
  have h2 : P.coeff (p - 1) = 1 := by rw [← hd]; exact hP
  have h3 : ∀ x : ZMod p, x ^ (p - 1) = 1 - (if x = 0 then 1 else 0) := by
    intro x
    split_ifs with h
    · rw [h, zero_pow (by omega)]; ring
    · rw [ZMod.pow_card_sub_one_eq_one h]; ring
  simp only [h2, one_mul, h3, sum_sub_distrib]
  simp

lemma count_places (a b c : ZMod p) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((univ : Finset (ZMod p)) \ {a, b, c}).card + 3 = p := by
  have h1 : ({a, b, c} : Finset (ZMod p)).card = 3 := card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  have h2 := card_sdiff_add_card_eq_card (subset_univ ({a, b, c} : Finset (ZMod p)))
  rw [h1, card_univ, ZMod.card] at h2
  exact h2

/-- Steps 3 to 5, positive exponents with sum `p - 1`. -/
lemma all_pos (hp3 : 3 < p) (a b c : ZMod p) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i j k : ℕ)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hs : i + j + k = p - 1)
    (h : ∀ x, x ≠ a → x ≠ b → x ≠ c → (x - a) ^ i * (x - b) ^ j * (x - c) ^ k = 1) : False := by
  have hm : ∀ (t : ZMod p) (n : ℕ), ((X - C t) ^ n).Monic := fun t n => (monic_X_sub_C t).pow n
  have hd : ∀ (t : ZMod p) (n : ℕ), ((X - C t) ^ n).natDegree = n := by
    intro t n; rw [(monic_X_sub_C t).natDegree_pow, natDegree_X_sub_C, mul_one]
  have h1 := sum_monic ((X - C a) ^ i * (X - C b) ^ j * (X - C c) ^ k)
    (((hm a i).mul (hm b j)).mul (hm c k))
    (by rw [((hm a i).mul (hm b j)).natDegree_mul (hm c k), (hm a i).natDegree_mul (hm b j), hd, hd, hd, hs])
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h1
  rw [← sum_sdiff (subset_univ ({a, b, c} : Finset (ZMod p)))] at h1
  have h2 : ∑ x ∈ ({a, b, c} : Finset (ZMod p)), (x - a) ^ i * (x - b) ^ j * (x - c) ^ k = 0 := by
    apply sum_eq_zero
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [sub_self, zero_pow hi.ne']; ring
    · rw [sub_self, zero_pow hj.ne']; ring
    · rw [sub_self, zero_pow hk.ne']; ring
  have h3 : ∑ x ∈ univ \ ({a, b, c} : Finset (ZMod p)), (x - a) ^ i * (x - b) ^ j * (x - c) ^ k
      = ((univ : Finset (ZMod p)) \ {a, b, c}).card := by
    rw [sum_congr rfl (g := fun _ => (1 : ZMod p)), sum_const, nsmul_one]
    intro x hx
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hx
    exact h x hx.1 hx.2.1 hx.2.2
  rw [h2, h3, add_zero] at h1
  have h4 : (((univ : Finset (ZMod p)) \ {a, b, c}).card : ZMod p) + 3 = 0 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) (count_places a b c hab hac hbc)
    push_cast at this
    rw [this]; exact ZMod.natCast_self p
  have h5 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h4 - h1
  rw [ZMod.natCast_eq_zero_iff] at h5
  have := Nat.le_of_dvd (by norm_num) h5
  omega

/-- Steps 6 and 7: one exponent is zero; then the first one is at least `p - 2`. -/
lemma one_zero (a b c : ZMod p) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i j : ℕ)
    (hi : 0 < i) (hs : i + j = p - 1)
    (h : ∀ x, x ≠ a → x ≠ b → x ≠ c → (x - a) ^ i * (x - b) ^ j = 1) : p ≤ i + 2 := by
  set S := (univ : Finset (ZMod p)) \ {a, b, c} with hS
  have hmem : ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    intro x hx
    simpa only [hS, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] using hx
  have hinj : Set.InjOn (fun x => (x - a) / (x - b)) (S : Set (ZMod p)) := by
    intro x hx y hy hxy
    have h1 := sub_ne_zero.2 (hmem x hx).2.1
    have h2 := sub_ne_zero.2 (hmem y hy).2.1
    simp only at hxy
    rw [div_eq_div_iff h1 h2] at hxy
    have h3 : (x - y) * (a - b) = 0 := by linear_combination hxy
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact sub_eq_zero.1 h4
    · exact absurd (sub_eq_zero.1 h4) hab
  have h1 : (1 : ZMod p) ∉ S.image (fun x => (x - a) / (x - b)) := by
    intro h'
    obtain ⟨x, hx, hx1⟩ := mem_image.1 h'
    have h2 := sub_ne_zero.2 (hmem x hx).2.1
    rw [div_eq_one_iff_eq h2] at hx1
    exact hab (by linear_combination -hx1)
  have hsub : insert (1 : ZMod p) (S.image (fun x => (x - a) / (x - b))) ⊆ (nthRoots i (1 : ZMod p)).toFinset := by
    intro u hu
    rw [Multiset.mem_toFinset, mem_nthRoots hi]
    rcases mem_insert.1 hu with rfl | hu
    · exact one_pow i
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
      obtain ⟨h2, h3, h4⟩ := hmem x hx
      have h5 := sub_ne_zero.2 h3
      have h6 := h x h2 h3 h4
      have h7 : (x - b) ^ i * (x - b) ^ j = 1 := by
        rw [← pow_add, hs]; exact ZMod.pow_card_sub_one_eq_one h5
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ h5)]
      exact mul_right_cancel₀ (pow_ne_zero j h5) (h6.trans h7.symm)
  have h2 := card_le_card hsub
  rw [card_insert_of_notMem h1, card_image_of_injOn hinj] at h2
  have h3 := h2.trans ((Multiset.toFinset_card_le _).trans (card_nthRoots i 1))
  have h4 : S.card + 3 = p := count_places a b c hab hac hbc
  omega

lemma red (y : ZMod p) (hy : y ≠ 0) (i : ℕ) : y ^ i = y ^ (i % (p - 1)) := by
  conv_lhs => rw [← Nat.div_add_mod i (p - 1), pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hy,
    one_pow, one_mul]

/-- USA TST 2009 Problem 8. Let `p > 5` be a prime, `a, b, c` integers with no difference divisible by
`p`, and `i, j, k` nonnegative integers with `p - 1 ∣ i + j + k`. If `p` divides
`(x-a)(x-b)(x-c)[(x-a)^i (x-b)^j (x-c)^k - 1]` for all integers `x`, then `p - 1` divides each of
`i, j, k`. -/
theorem tst2009_p8 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (a b c : ℤ)
    (hab : ¬ (p : ℤ) ∣ a - b) (hac : ¬ (p : ℤ) ∣ a - c) (hbc : ¬ (p : ℤ) ∣ b - c) (i j k : ℕ)
    (hs : p - 1 ∣ i + j + k)
    (h : ∀ x : ℤ, (p : ℤ) ∣
      (x - a) * (x - b) * (x - c) * ((x - a) ^ i * (x - b) ^ j * (x - c) ^ k - 1)) :
    p - 1 ∣ i ∧ p - 1 ∣ j ∧ p - 1 ∣ k := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hne : ∀ s t : ℤ, ¬ (p : ℤ) ∣ s - t → (s : ZMod p) ≠ t := by
    intro s t hst h'
    apply hst
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h', sub_self]
  have hab' := hne a b hab
  have hac' := hne a c hac
  have hbc' := hne b c hbc
  -- steps 1 and 2
  obtain ⟨i', hi'⟩ : ∃ i', i' = i % (p - 1) := ⟨_, rfl⟩
  obtain ⟨j', hj'⟩ : ∃ j', j' = j % (p - 1) := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k', k' = k % (p - 1) := ⟨_, rfl⟩
  have hG : ∀ x : ZMod p, x ≠ a → x ≠ b → x ≠ c → (x - a) ^ i' * (x - b) ^ j' * (x - c) ^ k' = 1 := by
    intro x hxa hxb hxc
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h z)
    push_cast at h1
    have ha := sub_ne_zero.2 hxa
    have hb := sub_ne_zero.2 hxb
    have hc := sub_ne_zero.2 hxc
    have h2 := (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (mul_ne_zero ha hb) hc)
    rw [red _ ha i, red _ hb j, red _ hc k, ← hi', ← hj', ← hk'] at h2
    exact sub_eq_zero.1 h2
  have hq : 0 < p - 1 := by omega
  have hi1 : i' < p - 1 := hi' ▸ Nat.mod_lt _ hq
  have hj1 : j' < p - 1 := hj' ▸ Nat.mod_lt _ hq
  have hk1 : k' < p - 1 := hk' ▸ Nat.mod_lt _ hq
  have hs' : p - 1 ∣ i' + j' + k' := by
    rw [hi', hj', hk', Nat.dvd_iff_mod_eq_zero]
    rw [Nat.dvd_iff_mod_eq_zero] at hs
    rw [← hs]; simp [Nat.add_mod]
  obtain ⟨m, hm⟩ := hs'
  have hm3 : m < 3 := by
    by_contra h'
    have : (p - 1) * 3 ≤ (p - 1) * m := Nat.mul_le_mul_left _ (not_lt.1 h')
    omega
  have key : i' = 0 ∧ j' = 0 ∧ k' = 0 := by
    by_cases hi0 : i' = 0
    · by_cases hj0 : j' = 0
      · refine ⟨hi0, hj0, ?_⟩
        interval_cases m <;> omega
      · by_cases hk0 : k' = 0
        · refine ⟨hi0, ?_, hk0⟩
          interval_cases m <;> omega
        · exfalso
          have hsum : j' + k' = p - 1 := by interval_cases m <;> omega
          have h1 := one_zero (b : ZMod p) c a hbc' hab'.symm hac'.symm j' k' (by omega) hsum
            (fun x h1 h2 h3 => by simpa [hi0] using hG x h3 h1 h2)
          have h2 := one_zero (c : ZMod p) b a hbc'.symm hac'.symm hab'.symm k' j' (by omega) (by omega)
            (fun x h1 h2 h3 => by have := hG x h3 h2 h1; rw [hi0, pow_zero, one_mul] at this; rw [mul_comm]; exact this)
          omega
    · by_cases hj0 : j' = 0
      · by_cases hk0 : k' = 0
        · refine ⟨?_, hj0, hk0⟩
          interval_cases m <;> omega
        · exfalso
          have hsum : i' + k' = p - 1 := by interval_cases m <;> omega
          have h1 := one_zero (a : ZMod p) c b hac' hab' hbc'.symm i' k' (by omega) hsum
            (fun x h1 h2 h3 => by simpa [hj0] using hG x h1 h3 h2)
          have h2 := one_zero (c : ZMod p) a b hac'.symm hbc'.symm hab' k' i' (by omega) (by omega)
            (fun x h1 h2 h3 => by have := hG x h2 h3 h1; rw [hj0, pow_zero, mul_one] at this; rw [mul_comm]; exact this)
          omega
      · by_cases hk0 : k' = 0
        · exfalso
          have hsum : i' + j' = p - 1 := by interval_cases m <;> omega
          have h1 := one_zero (a : ZMod p) b c hab' hac' hbc' i' j' (by omega) hsum
            (fun x h1 h2 h3 => by simpa [hk0] using hG x h1 h2 h3)
          have h2 := one_zero (b : ZMod p) a c hab'.symm hbc' hac' j' i' (by omega) (by omega)
            (fun x h1 h2 h3 => by have := hG x h2 h1 h3; rw [hk0, pow_zero, mul_one] at this; rw [mul_comm]; exact this)
          omega
        · exfalso
          have hm12 : i' + j' + k' = p - 1 ∨ i' + j' + k' = 2 * (p - 1) := by
            interval_cases m <;> omega
          rcases hm12 with h1 | h1
          · exact all_pos (by omega) (a : ZMod p) b c hab' hac' hbc' i' j' k' (by omega) (by omega)
              (by omega) h1 hG
          · refine all_pos (by omega) (a : ZMod p) b c hab' hac' hbc' (p - 1 - i') (p - 1 - j') (p - 1 - k')
              (by omega) (by omega) (by omega) (by omega) (fun x hxa hxb hxc => ?_)
            have e : ∀ (y : ZMod p) (n : ℕ), y ≠ 0 → n < p - 1 → y ^ (p - 1 - n) * y ^ n = 1 := by
              intro y n hy hn
              rw [← pow_add, Nat.sub_add_cancel hn.le]; exact ZMod.pow_card_sub_one_eq_one hy
            have e1 := e _ i' (sub_ne_zero.2 hxa) hi1
            have e2 := e _ j' (sub_ne_zero.2 hxb) hj1
            have e3 := e _ k' (sub_ne_zero.2 hxc) hk1
            have e4 := hG x hxa hxb hxc
            calc _ = ((x - a) ^ (p - 1 - i') * (x - b) ^ (p - 1 - j') * (x - c) ^ (p - 1 - k'))
                  * ((x - a) ^ i' * (x - b) ^ j' * (x - c) ^ k') := by rw [e4, mul_one]
              _ = ((x - a) ^ (p - 1 - i') * (x - a) ^ i') * ((x - b) ^ (p - 1 - j') * (x - b) ^ j')
                  * ((x - c) ^ (p - 1 - k') * (x - c) ^ k') := by ring
              _ = 1 := by rw [e1, e2, e3]; ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [Nat.dvd_iff_mod_eq_zero]
  · rw [← hi']; exact key.1
  · rw [← hj']; exact key.2.1
  · rw [← hk']; exact key.2.2

#print axioms tst2009_p8
