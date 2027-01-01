import Mathlib

open Finset MvPolynomial

/-- The polynomial `∏_{k<N} (x_1 + ... + x_n - k)`. -/
noncomputable def F (n N : ℕ) : MvPolynomial (Fin n) ℤ := ∏ k ∈ range N, (∑ i, X i - C (k : ℤ))

/-- Step 5: no term has degree above `N`, and every monomial of degree `N` has a positive
coefficient. -/
lemma top (n N : ℕ) (m : Fin n →₀ ℕ) :
    (N < m.degree → (F n N).coeff m = 0) ∧ (m.degree = N → 0 < (F n N).coeff m) := by
  classical
  induction N generalizing m with
  | zero =>
    rw [F, range_zero, prod_empty]
    constructor
    · intro h
      rw [coeff_one, if_neg]
      rintro rfl; simp at h
    · intro h
      rw [Finsupp.degree_eq_zero_iff] at h
      rw [h]; simp
  | succ N ih =>
    have h1 : (F n (N + 1)).coeff m = ∑ i, (if i ∈ m.support then (F n N).coeff (m - Finsupp.single i 1) else 0)
        - (F n N).coeff m * N := by
      rw [F, prod_range_succ, ← F, mul_sub, mul_sum, MvPolynomial.coeff_sub, coeff_sum,
        mul_comm (F n N) (C (N : ℤ)), coeff_C_mul, mul_comm (N : ℤ)]
      congr 1
      exact sum_congr rfl fun i _ => coeff_mul_X' _ _ _
    have hdeg : ∀ i ∈ m.support, (m - Finsupp.single i 1).degree + 1 = m.degree := by
      intro i hi
      have h2 : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        apply tsub_add_cancel_of_le
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
      conv_rhs => rw [← h2]
      rw [map_add, Finsupp.degree_single]
    constructor
    · intro h
      rw [h1, (ih m).1 (by omega), zero_mul, sub_zero]
      apply sum_eq_zero
      intro i _
      split_ifs with hi
      · exact (ih _).1 (by have := hdeg i hi; omega)
      · rfl
    · intro h
      rw [h1, (ih m).1 (by omega), zero_mul, sub_zero, ← sum_filter]
      apply sum_pos
      · intro i hi
        have hi := (mem_filter.1 hi).2
        exact (ih _).2 (by have := hdeg i hi; omega)
      · have h3 : m ≠ 0 := by rintro rfl; simp at h
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h3
        exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩

/-- Steps 2 and 3: the coefficients of the terms with all variables in `B` have sum `0`. -/
lemma corner (n : ℕ) (B : Finset (Fin n)) :
    ∑ m ∈ (F n (n + 1)).support.filter (fun m => m.support ⊆ B), (F n (n + 1)).coeff m = 0 := by
  classical
  have h1 : eval (fun i => if i ∈ B then (1 : ℤ) else 0) (F n (n + 1)) = 0 := by
    rw [F, map_prod]
    apply prod_eq_zero (i := B.card)
    · rw [mem_range]
      have := card_le_univ B
      rw [Fintype.card_fin] at this; omega
    · simp
  rw [eval_eq] at h1
  rw [sum_filter]
  refine (sum_congr rfl ?_).trans h1
  intro m _
  split_ifs with h
  · rw [prod_eq_one, mul_one]
    intro i hi
    rw [if_pos (h hi), one_pow]
  · obtain ⟨i, hi, hiB⟩ := not_subset.1 h
    rw [prod_eq_zero hi, mul_zero]
    rw [if_neg hiB, zero_pow (Finsupp.mem_support_iff.1 hi)]

/-- Step 4: the coefficients of the terms with variable set exactly `B` have sum `0`. -/
lemma color_sum (n : ℕ) (B : Finset (Fin n)) :
    ∑ m ∈ (F n (n + 1)).support.filter (fun m => m.support = B), (F n (n + 1)).coeff m = 0 := by
  classical
  induction B using Finset.strongInduction with
  | H B ih =>
    have h1 := corner n B
    have h2 := sum_fiberwise_of_maps_to (s := (F n (n + 1)).support.filter (fun m => m.support ⊆ B))
      (t := B.powerset) (g := fun m => m.support) (fun m hm => mem_powerset.2 (mem_filter.1 hm).2)
      (fun m => (F n (n + 1)).coeff m)
    rw [h1, sum_eq_single B] at h2
    · rw [← h2]
      apply sum_congr _ fun _ _ => rfl
      ext m
      simp only [mem_filter]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨⟨h3, h4.subset⟩, h4⟩
      · rintro ⟨⟨h3, _⟩, h4⟩; exact ⟨h3, h4⟩
    · intro A hA hAB
      rw [← ih A (Finset.ssubset_iff_subset_ne.2 ⟨mem_powerset.1 hA, hAB⟩)]
      apply sum_congr _ fun _ _ => rfl
      ext m
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h3, _⟩, h4⟩; exact ⟨h3, h4⟩
      · rintro ⟨h3, h4⟩; exact ⟨⟨h3, h4 ▸ mem_powerset.1 hA⟩, h4⟩
    · intro h; exact absurd (mem_powerset_self B) h

/-- Step 5: every non-empty set of variables occurs. -/
lemma used (n : ℕ) (B : Finset (Fin n)) (hB : B.Nonempty) :
    ∃ m ∈ (F n (n + 1)).support, m.support = B := by
  classical
  obtain ⟨i0, hi0⟩ := hB
  have hcard : B.card ≤ n := by
    have := card_le_univ B
    rwa [Fintype.card_fin] at this
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
    fun i => if i ∈ B then 1 + (if i = i0 then n + 1 - B.card else 0) else 0
  have hm : ∀ i, m i = if i ∈ B then 1 + (if i = i0 then n + 1 - B.card else 0) else 0 := fun _ => rfl
  refine ⟨m, ?_, ?_⟩
  · rw [mem_support_iff]
    apply ne_of_gt
    apply (top n (n + 1) m).2
    rw [Finsupp.degree_eq_sum]
    simp only [hm]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_add_distrib, sum_ite_eq' B i0, if_pos hi0]
    simp only [sum_const, smul_eq_mul, mul_one]
    omega
  · ext i
    rw [Finsupp.mem_support_iff, hm]
    by_cases h : i ∈ B <;> simp [h]

/-- USA TST 2026 Problem 1. For a positive integer `n`, the non-zero coefficients of
`f(x_1, ..., x_n) = ∏_{k=0}^{n} (x_1 + ... + x_n - k)` can be painted with `2^n - 1` colors such that
the coefficients of each color have sum `0` and each color is used at least once. (The polynomial is
taken after collecting equal monomials, over the integers; painting a coefficient means giving a
color to its monomial, so `color` is a function on monomials of which only the values on the support
of `f` matter.) -/
theorem tst2026_p1 (n : ℕ) (hn : 0 < n) (f : MvPolynomial (Fin n) ℤ)
    (hf : f = ∏ k ∈ range (n + 1), (∑ i, X i - C (k : ℤ))) :
    ∃ color : (Fin n →₀ ℕ) → Fin (2 ^ n - 1),
      (∀ c, ∑ m ∈ f.support.filter (fun m => color m = c), f.coeff m = 0) ∧
      (∀ c, ∃ m ∈ f.support, color m = c) := by
  classical
  have hf' : f = F n (n + 1) := hf
  rw [hf']
  have hcard : Fintype.card {A : Finset (Fin n) // A.Nonempty} = 2 ^ n - 1 := by
    rw [Fintype.card_subtype]
    have : (univ.filter fun A : Finset (Fin n) => A.Nonempty) = univ.erase ∅ := by
      ext A; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, nonempty_iff_ne_empty]
    rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hcard
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  let color : (Fin n →₀ ℕ) → Fin (2 ^ n - 1) := fun m =>
    if h : m.support.Nonempty then e ⟨m.support, h⟩ else ⟨0, by omega⟩
  -- step 1: there is no constant term
  have h0 : ∀ m ∈ (F n (n + 1)).support, m.support.Nonempty := by
    intro m hm
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    have h3 := color_sum n ∅
    rw [sum_eq_single (0 : Fin n →₀ ℕ)] at h3
    · exact (mem_support_iff.1 hm) h3
    · intro b hb hb0
      exact absurd (Finsupp.support_eq_empty.1 (mem_filter.1 hb).2) hb0
    · intro h
      exact absurd (mem_filter.2 ⟨hm, Finsupp.support_zero⟩) h
  have hcol : ∀ m ∈ (F n (n + 1)).support, ∀ c, color m = c ↔ m.support = (e.symm c).1 := by
    intro m hm c
    have h4 : color m = e ⟨m.support, h0 m hm⟩ := dif_pos (h0 m hm)
    rw [h4, ← Equiv.eq_symm_apply, Subtype.ext_iff]
  refine ⟨color, fun c => ?_, fun c => ?_⟩
  · rw [filter_congr fun m hm => hcol m hm c]
    exact color_sum n _
  · obtain ⟨m, hm, hmB⟩ := used n (e.symm c).1 (e.symm c).2
    exact ⟨m, hm, (hcol m hm c).2 hmB⟩

#print axioms tst2026_p1
