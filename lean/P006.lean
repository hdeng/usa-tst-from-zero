import Mathlib

open Finset Polynomial

/-- Step 1: writing a polynomial with the products `(X - 1)(X - 3)...`, up to a multiple of the next
product. -/
lemma blocks (P : ℤ[X]) (K : ℕ) : ∃ c : ℕ → ℤ, ∃ R : ℤ[X],
    P = ∑ k ∈ range K, C (c k) * ∏ j ∈ range k, (X - C (2 * (j : ℤ) + 1))
      + (∏ j ∈ range K, (X - C (2 * (j : ℤ) + 1))) * R := by
  induction K with
  | zero => exact ⟨0, P, by simp⟩
  | succ K ih =>
    obtain ⟨c, R, h⟩ := ih
    obtain ⟨R', hR'⟩ : (X - C (2 * (K : ℤ) + 1)) ∣ R - C (R.eval (2 * (K : ℤ) + 1)) :=
      X_sub_C_dvd_sub_C_eval
    refine ⟨fun k => if k = K then R.eval (2 * (K : ℤ) + 1) else c k, R', ?_⟩
    rw [sum_range_succ, prod_range_succ]
    simp only [ite_true]
    rw [sum_congr rfl (fun k hk => by rw [ite_eq_right (mem_range.1 hk).ne])]
    have h2 : R = (X - C (2 * (K : ℤ) + 1)) * R' + C (R.eval (2 * (K : ℤ) + 1)) := by
      rw [← hR']; ring
    conv_lhs => rw [h, h2]
    ring

/-- Step 2: the values of the products at odd numbers. -/
lemma block_val (k t : ℕ) : ∏ j ∈ range k, ((2 * (t : ℤ) + 1) - (2 * (j : ℤ) + 1))
    = 2 ^ k * k.factorial * (t.choose k : ℤ) := by
  have h1 : ∏ j ∈ range k, ((t : ℤ) - j) = (t.descFactorial k : ℤ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ, ih, Nat.descFactorial_succ]
      rcases Nat.lt_or_ge t k with h | h
      · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp
      · push_cast [Nat.cast_sub h]; ring
  have h2 : ∀ j ∈ range k, ((2 * (t : ℤ) + 1) - (2 * (j : ℤ) + 1)) = 2 * ((t : ℤ) - j) := by
    intro j _; ring
  rw [prod_congr rfl h2, prod_mul_distrib, h1, Nat.descFactorial_eq_factorial_mul_choose]
  simp; ring

/-- The list that belongs to given digits. -/
def lst {N : ℕ} (u : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (i : Fin N) : ℤ :=
  ((2 * u.1 + 1) + (2 * u.2.1 + 1) * (2 * (i : ℕ)) + u.2.2.1 * (8 * ((i : ℕ).choose 2 : ℕ))
    + u.2.2.2.1 * (48 * ((i : ℕ).choose 3 : ℕ)) + u.2.2.2.2.1 * (384 * ((i : ℕ).choose 4 : ℕ))
    + u.2.2.2.2.2 * (3840 * ((i : ℕ).choose 5 : ℕ))) % 1024

/-- The digit box. -/
def digitBox : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  range (2 ^ 9) ×ˢ range (2 ^ 8) ×ˢ range (2 ^ 7) ×ˢ range (2 ^ 6) ×ˢ range (2 ^ 3) ×ˢ range (2 ^ 2)

/-- Steps 3 to 7: a complete sequence is given by its digits. -/
lemma digits {N : ℕ} (r : Fin N → ℤ) (P : ℤ[X]) (z o : Fin N) (hz : (z : ℕ) = 0) (ho : (o : ℕ) = 1)
    (hP : ∀ i : Fin N, r i = P.eval (2 * ((i : ℕ) : ℤ) + 1) % 1024)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ i : Fin N, r i = 2 * ((σ i : ℕ) : ℤ) + 1) :
    ∃ u ∈ digitBox, lst u = r := by
  obtain ⟨c, R, hc⟩ := blocks P 6
  have hval : ∀ t : ℕ, ∃ w : ℤ, P.eval (2 * (t : ℤ) + 1) = c 0 + c 1 * (2 * t) + c 2 * (8 * (t.choose 2 : ℕ))
      + c 3 * (48 * (t.choose 3 : ℕ)) + c 4 * (384 * (t.choose 4 : ℕ)) + c 5 * (3840 * (t.choose 5 : ℕ))
      + 1024 * w := by
    intro t
    refine ⟨45 * (t.choose 6 : ℕ) * R.eval (2 * (t : ℤ) + 1), ?_⟩
    have h1 := congrArg (eval (2 * (t : ℤ) + 1)) hc
    rw [h1, eval_add, eval_finsetSum, eval_mul, eval_prod]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, block_val]
    simp only [sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.factorial]
    push_cast; ring
  -- step 5
  have hc0 : c 0 % 2 = 1 := by
    obtain ⟨w, hw⟩ := hval 0
    have h1 := hP z
    have h2 := hσ z
    rw [hz, hw] at h1
    simp [Nat.choose] at h1
    omega
  -- step 6
  have hc1 : c 1 % 2 = 1 := by
    by_contra hne
    obtain ⟨q, hq⟩ : ∃ q, c 1 = 2 * q := ⟨c 1 / 2, by omega⟩
    have h1 : ∀ i : Fin N, r i % 4 = c 0 % 4 := by
      intro i
      obtain ⟨w, hw⟩ := hval i
      rw [hP i, hw, hq]
      have : ∀ x y z u v s : ℤ, (c 0 + 2 * q * (2 * x) + c 2 * (8 * y) + c 3 * (48 * z) + c 4 * (384 * u)
          + c 5 * (3840 * v) + 1024 * s) % 1024 % 4 = c 0 % 4 := by
        intro x y z u v s
        rw [Int.emod_emod_of_dvd _ (by norm_num)]
        rw [show c 0 + 2 * q * (2 * x) + c 2 * (8 * y) + c 3 * (48 * z) + c 4 * (384 * u)
          + c 5 * (3840 * v) + 1024 * s = c 0 + 4 * (q * x + c 2 * 2 * y + c 3 * 12 * z + c 4 * 96 * u
          + c 5 * 960 * v + 256 * s) by ring]
        omega
      exact this _ _ _ _ _ _
    have h2 := h1 (σ.symm z)
    have h3 := h1 (σ.symm o)
    rw [hσ, Equiv.apply_symm_apply] at h2 h3
    rw [hz] at h2; rw [ho] at h3
    push_cast at h2 h3
    omega
  -- the digits
  have hnat : ∀ x m : ℤ, 0 < m → (((x % m).toNat : ℕ) : ℤ) = x % m := fun x m hm =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')
  refine ⟨((c 0 / 2 % 512).toNat, (c 1 / 2 % 256).toNat, (c 2 % 128).toNat, (c 3 % 64).toNat,
    (c 4 % 8).toNat, (c 5 % 4).toNat), ?_, ?_⟩
  · simp only [digitBox, mem_product, mem_range]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · funext i
    obtain ⟨w, hw⟩ := hval i
    rw [hP i, hw, lst]
    simp only [hnat _ _ (show (0 : ℤ) < 512 by norm_num), hnat _ _ (show (0 : ℤ) < 256 by norm_num),
      hnat _ _ (show (0 : ℤ) < 128 by norm_num), hnat _ _ (show (0 : ℤ) < 64 by norm_num),
      hnat _ _ (show (0 : ℤ) < 8 by norm_num), hnat _ _ (show (0 : ℤ) < 4 by norm_num)]
    have a0 : 2 * (c 0 / 2 % 512) + 1 = c 0 - 1024 * (c 0 / 2 / 512) := by omega
    have a1 : 2 * (c 1 / 2 % 256) + 1 = c 1 - 512 * (c 1 / 2 / 256) := by omega
    have a2 : c 2 % 128 = c 2 - 128 * (c 2 / 128) := by omega
    have a3 : c 3 % 64 = c 3 - 64 * (c 3 / 64) := by omega
    have a4 : c 4 % 8 = c 4 - 8 * (c 4 / 8) := by omega
    have a5 : c 5 % 4 = c 5 - 4 * (c 5 / 4) := by omega
    rw [a0, a1, a2, a3, a4, a5]
    apply (Int.modEq_iff_dvd (n := 1024)).2
    exact ⟨w + (c 0 / 2 / 512) + (c 1 / 2 / 256) * ((i : ℕ) : ℤ) + (c 2 / 128) * ((i : ℕ).choose 2 : ℕ)
      + (c 3 / 64) * 3 * ((i : ℕ).choose 3 : ℕ) + (c 4 / 8) * 3 * ((i : ℕ).choose 4 : ℕ)
      + (c 5 / 4) * 15 * ((i : ℕ).choose 5 : ℕ), by ring⟩

lemma cover {α β : Type*} [DecidableEq β] (D : Finset α) (f : α → β) (S : Set β)
    (h : ∀ r ∈ S, ∃ u ∈ D, f u = r) : S.encard ≤ (D.card : ℕ∞) := by
  have h1 : S ⊆ ((D.image f : Finset β) : Set β) := fun r hr => mem_coe.2 (mem_image.2 (h r hr))
  refine (Set.encard_le_encard h1).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast card_image_le

/-- The bound for inputs `1, 3, ..., 2N - 1`. -/
lemma main_bound (N : ℕ) (hN : 1 < N) :
    {r : Fin N → ℤ | (∃ P : ℤ[X], ∀ i : Fin N, r i = P.eval (2 * ((i : ℕ) : ℤ) + 1) % 1024) ∧
      ∃ σ : Equiv.Perm (Fin N), ∀ i : Fin N, r i = 2 * ((σ i : ℕ) : ℤ) + 1}.encard ≤ 2 ^ 35 := by
  classical
  refine (cover digitBox lst _ ?_).trans ?_
  · rintro r ⟨⟨P, hP⟩, σ, hσ⟩
    exact digits r P ⟨0, by omega⟩ ⟨1, hN⟩ rfl rfl hP σ hσ
  · have hbox : digitBox.card = 2 ^ 35 := by
      simp only [digitBox, card_product, card_range]; norm_num
    rw [hbox]
    push_cast; exact le_rfl

/-- USA TST 2007 Problem 6. For a polynomial `P` with integer coefficients let `r(2i-1)`,
`i = 1, ..., 512`, be the remainder of `P(2i-1)` modulo `1024`. There are at most `2 ^ 35` sequences
`(r(1), r(3), ..., r(1023))` that are a permutation of `(1, 3, ..., 1023)`. The index `i : Fin 512`
stands for the input `2i + 1`. -/
theorem tst2007_p6 :
    {r : Fin 512 → ℤ | (∃ P : ℤ[X], ∀ i : Fin 512, r i = P.eval (2 * ((i : ℕ) : ℤ) + 1) % 1024) ∧
      ∃ σ : Equiv.Perm (Fin 512), ∀ i : Fin 512, r i = 2 * ((σ i : ℕ) : ℤ) + 1}.encard ≤ 2 ^ 35 :=
  main_bound 512 (by norm_num)

#print axioms tst2007_p6
