import Mathlib

open Finset

/-- Steps 1 to 9. With `N` the product of the chain `p_1 = x^2 + 1`, `p_(k+1) = (p_1 ... p_k)^2 + 1`
of length `m + 1` there are `2 ^ m` numbers `a` below `N / x` with `N ∣ a^2 + 1`. -/
lemma chain (x : ℕ) (hx : 2 ≤ x) (m : ℕ) : ∃ (N : ℕ) (A : Finset ℕ), A.card = 2 ^ m ∧ x ≤ N ∧
    N < x ^ 3 ^ (m + 1) ∧ ∀ a ∈ A, 0 < a ∧ x * a < N ∧ N ∣ a ^ 2 + 1 := by
  induction m with
  | zero =>
    refine ⟨x ^ 2 + 1, {x}, by simp, by nlinarith, ?_, ?_⟩
    · rw [zero_add, pow_one]; nlinarith [pow_two_nonneg x]
    · intro a ha
      rw [mem_singleton] at ha; subst ha
      exact ⟨by omega, by nlinarith, dvd_rfl⟩
  | succ m ih =>
    obtain ⟨N, A, hc, hxN, hN, hA⟩ := ih
    set p := N ^ 2 + 1 with hp
    have hpN : 2 * N < p := by nlinarith
    -- the two signs
    let f : ℕ × Bool → ℕ := fun q => if q.2 then q.1 * p + N else q.1 * p - N
    have hsub : ∀ a ∈ A, N < a * p := fun a ha => by nlinarith [(hA a ha).1]
    have hinj : Set.InjOn f ((A ×ˢ (univ : Finset Bool) : Finset (ℕ × Bool)) : Set (ℕ × Bool)) := by
      rintro ⟨a, s⟩ ha ⟨b, t⟩ hb h
      have ha := (mem_product.1 (mem_coe.1 ha)).1
      have hb := (mem_product.1 (mem_coe.1 hb)).1
      have h1 := hsub a ha
      have h2 := hsub b hb
      have hab : a = b := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h3 | h3
        · have h4 : (a + 1) * p ≤ b * p := Nat.mul_le_mul_right p h3
          rw [add_mul, one_mul] at h4
          cases s <;> cases t <;> simp [f] at h <;> omega
        · have h4 : (b + 1) * p ≤ a * p := Nat.mul_le_mul_right p h3
          rw [add_mul, one_mul] at h4
          cases s <;> cases t <;> simp [f] at h <;> omega
      subst hab
      cases s <;> cases t <;> simp [f] at h <;> first | rfl | omega
    refine ⟨N * p, (A ×ˢ (univ : Finset Bool)).image f, ?_, by nlinarith, ?_, ?_⟩
    · rw [card_image_of_injOn hinj, card_product, hc]; simp [pow_succ]
    · -- step 9
      have h1 : N + 1 ≤ x ^ 3 ^ (m + 1) := hN
      have h2 : (N + 1) ^ 3 ≤ (x ^ 3 ^ (m + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
      rw [← pow_mul, ← pow_succ] at h2
      refine lt_of_lt_of_le ?_ h2
      rw [hp]; nlinarith [pow_two_nonneg N]
    · intro a' ha'
      obtain ⟨⟨a, s⟩, has, rfl⟩ := mem_image.1 ha'
      have ha := (mem_product.1 has).1
      obtain ⟨h1, h2, h3⟩ := hA a ha
      have h4 := hsub a ha
      have h5 : x * a * p + p ≤ N * p := by
        have : (x * a + 1) * p ≤ N * p := Nat.mul_le_mul_right p h2
        rwa [add_mul, one_mul] at this
      have h6 : x * N < p := by nlinarith
      -- divisibility by the two coprime parts
      have hcop : N.Coprime p := by
        rw [hp, pow_two]; simp
      have hdiv : ∀ z : ℤ, (N : ℤ) ∣ z - a * p → (p : ℤ) ∣ z ^ 2 - N ^ 2 → ((N * p : ℕ) : ℤ) ∣ z ^ 2 + 1 := by
        intro z hz1 hz2
        push_cast
        apply IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 hcop)
        · obtain ⟨u, hu⟩ := hz1
          obtain ⟨v, hv⟩ := h3
          have hz : z = N * u + a * p := by linear_combination hu
          have hv' : (a : ℤ) ^ 2 + 1 = N * v := by exact_mod_cast hv
          have hp' : (p : ℤ) = N ^ 2 + 1 := by rw [hp]; push_cast; ring
          rw [hz, hp']
          refine ⟨N * u ^ 2 + 2 * u * a * (N ^ 2 + 1) + a ^ 2 * N * (N ^ 2 + 2) + v, ?_⟩
          linear_combination hv'
        · obtain ⟨u, hu⟩ := hz2
          have hp' : (p : ℤ) = N ^ 2 + 1 := by rw [hp]; push_cast; ring
          exact ⟨u + 1, by linear_combination hu - hp'⟩
      cases s
      · have hv : f (a, false) = a * p - N := by simp [f]
        rw [hv]
        have hz : ((a * p - N : ℕ) : ℤ) = a * p - N := by push_cast [Nat.cast_sub h4.le]; ring
        refine ⟨by omega, ?_, ?_⟩
        · calc x * (a * p - N) ≤ x * (a * p) := Nat.mul_le_mul_left x (Nat.sub_le _ _)
            _ < N * p := by rw [← mul_assoc]; omega
        · have := hdiv ((a * p - N : ℕ) : ℤ) (by rw [hz]; exact ⟨-1, by ring⟩)
            (by rw [hz]; exact ⟨a ^ 2 * p - 2 * a * N, by ring⟩)
          exact_mod_cast this
      · have hv : f (a, true) = a * p + N := by simp [f]
        rw [hv]
        refine ⟨by omega, ?_, ?_⟩
        · rw [mul_add, ← mul_assoc]; omega
        · have := hdiv ((a * p + N : ℕ) : ℤ) (by push_cast; exact ⟨1, by ring⟩)
            (by push_cast; exact ⟨a ^ 2 * p + 2 * a * N, by ring⟩)
          exact_mod_cast this

/-- The statement for sequences of `n + 1 ≤ 2 ^ m` numbers, with an explicit `ε`. -/
lemma main (n m : ℕ) (hn : n + 1 ≤ 2 ^ m) :
    {a : Fin (n + 1) → ℕ | StrictMono a ∧ (∀ i, 0 < a i) ∧
      (a (Fin.last n) : ℝ) ^ (1 + 1 / ((3 ^ (m + 1) : ℕ) : ℝ)) < ((univ.gcd fun i => a i ^ 2 + 1 : ℕ) : ℝ)}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  set x := (B (Fin.last n)) ^ 2 + 2 with hx
  obtain ⟨N, A, hc, hxN, hN, hA⟩ := chain x (by omega) m
  obtain ⟨A', hA', hc'⟩ := exists_subset_card_eq (n := (n + 1)) (s := A) (by rw [hc]; exact hn)
  obtain ⟨a, ha, haA⟩ : ∃ a : Fin (n + 1) → ℕ, StrictMono a ∧ ∀ i, a i ∈ A' :=
    ⟨A'.orderEmbOfFin hc', (A'.orderEmbOfFin hc').strictMono, fun i => orderEmbOfFin_mem _ _ i⟩
  have hprop := fun i => hA (a i) (hA' (haA i))
  have hgcd : N ∣ univ.gcd fun i => a i ^ 2 + 1 := Finset.dvd_gcd fun i _ => (hprop i).2.2
  have hgpos : 0 < univ.gcd fun i => a i ^ 2 + 1 := by
    apply Nat.pos_of_ne_zero
    intro h
    have := Finset.gcd_eq_zero_iff.1 h (Fin.last n) (mem_univ _)
    omega
  have hle : N ≤ univ.gcd fun i => a i ^ 2 + 1 := Nat.le_of_dvd hgpos hgcd
  have hmem := hB (a := a) (by
    refine ⟨ha, fun i => (hprop i).1, ?_⟩
    refine lt_of_lt_of_le ?_ (show (N : ℝ) ≤ _ by exact_mod_cast hle)
    obtain ⟨h1, h2, -⟩ := hprop (Fin.last n)
    set b := a (Fin.last n)
    -- step 10
    have hb0 : (0 : ℝ) < b := by exact_mod_cast h1
    have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have h3 : (b : ℝ) ^ (1 / ((3 ^ (m + 1) : ℕ) : ℝ)) ≤ x := by
      have h4 : (b : ℝ) ≤ (x : ℝ) ^ (3 ^ (m + 1) : ℕ) := by
        have : b ≤ x ^ 3 ^ (m + 1) := by nlinarith
        exact_mod_cast this
      calc (b : ℝ) ^ (1 / ((3 ^ (m + 1) : ℕ) : ℝ)) ≤ ((x : ℝ) ^ (3 ^ (m + 1) : ℕ)) ^ (1 / ((3 ^ (m + 1) : ℕ) : ℝ)) :=
            Real.rpow_le_rpow hb0.le h4 (by positivity)
        _ = x := by rw [one_div]; exact Real.pow_rpow_inv_natCast hx0.le (by positivity)
    rw [Real.rpow_add hb0, Real.rpow_one]
    calc (b : ℝ) * (b : ℝ) ^ (1 / ((3 ^ (m + 1) : ℕ) : ℝ)) ≤ b * x := by gcongr
      _ < N := by rw [mul_comm]; exact_mod_cast h2)
  have h1 := hmem (Fin.last n)
  have h2 := Nat.le_of_dvd (by positivity) (hprop (Fin.last n)).2.2
  have h3 : (a (Fin.last n)) ^ 2 ≤ (B (Fin.last n)) ^ 2 := Nat.pow_le_pow_left h1 2
  omega

/-- USA TST 2025 Problem 6. There is a real `ε > 0` such that infinitely many sequences
`0 < a_1 < a_2 < ... < a_2025` of integers satisfy
`gcd(a_1^2 + 1, ..., a_2025^2 + 1) > a_2025 ^ (1 + ε)`. Here `a 0, ..., a 2024` are the terms, and
`Fin.last 2024` is the last index. -/
theorem tst2025_p6 : ∃ ε : ℝ, 0 < ε ∧
    {a : Fin 2025 → ℕ | StrictMono a ∧ (∀ i, 0 < a i) ∧
      (a (Fin.last 2024) : ℝ) ^ (1 + ε) < ((univ.gcd fun i => a i ^ 2 + 1 : ℕ) : ℝ)}.Infinite :=
  ⟨1 / ((3 ^ (11 + 1) : ℕ) : ℝ), by positivity, main 2024 11 (by norm_num)⟩

#print axioms tst2025_p6
