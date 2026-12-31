import Mathlib

/-- The impossible case with a positive first summand, in natural numbers.
Here `a = n + 2` leaves `3` modulo `4` and `a * M = x ^ 2 + 11 ^ 2`. -/
lemma no_factor (a M x : ℕ) (ha : a % 4 = 3) (h : x ^ 2 + 11 ^ 2 = a * M)
    (hM : 11 ∣ a → ¬ 11 ∣ M) : False := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hN0 : a * M ≠ 0 := by rw [← h]; positivity
  have hM0 : M ≠ 0 := right_ne_zero_of_mul hN0
  have hN := (Nat.eq_sq_add_sq_iff (n := a * M)).1 ⟨x, 11, h.symm⟩
  have hsq : ∃ u v : ℕ, a = u ^ 2 + v ^ 2 := by
    apply (Nat.eq_sq_add_sq_iff (n := a)).2
    intro q hq hq3
    have hp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqa : q ∣ a := Nat.dvd_of_mem_primeFactors hq
    haveI : Fact q.Prime := ⟨hp⟩
    have hq11 : q = 11 := by
      by_contra hne
      have h11 : ((11 : ℕ) : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        exact hne ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 hd)
      have hz : ((x ^ 2 + 11 ^ 2 : ℕ) : ZMod q) = 0 := by
        rw [ZMod.natCast_eq_zero_iff, h]; exact Dvd.dvd.mul_right hqa M
      refine ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (p := q) (x := (x : ZMod q)) h11 ?_ hq3
      push_cast at hz ⊢
      linear_combination hz
    subst hq11
    have h1 := hN 11 (by
      rw [Nat.mem_primeFactors]; exact ⟨hp, Dvd.dvd.mul_right hqa M, hN0⟩) hq3
    rwa [padicValNat.mul ha0 hM0, padicValNat.eq_zero_of_not_dvd (hM hqa), add_zero] at h1
  obtain ⟨u, v, huv⟩ := hsq
  have hu : u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := by
    have : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hv : v ^ 2 % 4 = 0 ∨ v ^ 2 % 4 = 1 := by
    have : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]
  omega

/-- USA TST 2008 Problem 4. For no integer `n` is `n ^ 7 + 7` a perfect square. -/
theorem tst2008_p4 (n : ℤ) : ¬ ∃ x : ℤ, n ^ 7 + 7 = x ^ 2 := by
  rintro ⟨x, hx⟩
  have hn2 : -2 < n := by
    by_contra hlt
    have h2 : n ≤ -2 := by omega
    have h3 : (2 : ℤ) ^ 7 ≤ (-n) ^ 7 := pow_le_pow_left₀ (by norm_num) (by omega) 7
    nlinarith [sq_nonneg x, (by ring : (-n) ^ 7 = - n ^ 7)]
  have hmod : n % 4 = 1 := by
    have h4 : (n ^ 7 + 7) % 4 = x ^ 2 % 4 := by rw [hx]
    have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have hn4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hn4 with h | h | h | h <;> rcases hx4 with h' | h' | h' | h' <;>
      simp [Int.add_emod, pow_succ, Int.mul_emod, h, h'] at h4 ⊢
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = n + 2 := ⟨(n + 2).toNat, by omega⟩
  set M : ℤ := n ^ 6 - 2 * n ^ 5 + 4 * n ^ 4 - 8 * n ^ 3 + 16 * n ^ 2 - 32 * n + 64 with hMdef
  have hfac : x ^ 2 + 11 ^ 2 = (a : ℤ) * M := by rw [ha, hMdef, ← hx]; ring
  have hapos : (0 : ℤ) < a := by omega
  have hMpos : 0 < M := by
    have : 0 < (a : ℤ) * M := by rw [← hfac]; positivity
    exact (pos_iff_pos_of_mul_pos this).1 hapos
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = M := ⟨M.toNat, by omega⟩
  refine no_factor a m x.natAbs (by omega) ?_ ?_
  · zify; rw [sq_abs, hm]; exact hfac
  · intro h1 h2
    have h1' : (11 : ℤ) ∣ n + 2 := by rw [← ha]; exact_mod_cast h1
    have h2' : (11 : ℤ) ∣ M := by rw [← hm]; exact_mod_cast h2
    have h3 : (11 : ℤ) ∣ 448 := by
      have : (448 : ℤ) = M - (n + 2) * (n ^ 5 - 4 * n ^ 4 + 12 * n ^ 3 - 32 * n ^ 2 + 80 * n - 192) := by
        rw [hMdef]; ring
      rw [this]; exact dvd_sub h2' (Dvd.dvd.mul_right h1' _)
    norm_num at h3

#print axioms tst2008_p4
