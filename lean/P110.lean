import Mathlib

/-- `Works C` is the statement of the problem for the constant `C`: every finite list of at least
two positive non-integers with reciprocal sum `1` can be rounded (each term to its floor or to its
floor plus one, giving positive integers) so that the new reciprocal sum lies in `(1, C]`. -/
def Works (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : Fin n → ℝ,
    (∀ i, 0 < a i) → (∀ i, ∀ z : ℤ, a i ≠ z) → ∑ i, 1 / a i = 1 →
    ∃ b : Fin n → ℤ, (∀ i, 0 < b i) ∧ (∀ i, b i = ⌊a i⌋ ∨ b i = ⌊a i⌋ + 1) ∧
      1 < ∑ i, 1 / (b i : ℝ) ∧ ∑ i, 1 / (b i : ℝ) ≤ C

lemma works_three_halves : Works (3 / 2) := by
  intro n hn a hpos hint hsum
  have h1 : ∀ i, 1 < a i := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
      haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      exact exists_ne i
    have h2 : 1 / a i + 1 / a j ≤ ∑ k, 1 / a k := by
      rw [← Finset.sum_pair (f := fun k => 1 / a k) hj.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => (one_div_pos.2 (hpos k)).le)
    have h3 := one_div_pos.2 (hpos j)
    have h4 : 1 / a i < 1 := by linarith
    rwa [div_lt_one (hpos i)] at h4
  have hm : ∀ i, (1 : ℤ) ≤ ⌊a i⌋ := fun i => Int.le_floor.2 (by exact_mod_cast (h1 i).le)
  have hmR : ∀ i, (1 : ℝ) ≤ (⌊a i⌋ : ℝ) := fun i => by exact_mod_cast hm i
  have hlt : ∀ i, (⌊a i⌋ : ℝ) < a i := fun i =>
    lt_of_le_of_ne (Int.floor_le _) (fun h => hint i _ h.symm)
  -- `S k` is the total after the first `k` terms have been switched from up to down
  let b : ℕ → Fin n → ℤ := fun k i => if (i : ℕ) < k then ⌊a i⌋ else ⌊a i⌋ + 1
  let S : ℕ → ℝ := fun k => ∑ i, 1 / (b k i : ℝ)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hS0 : S 0 < 1 := by
    rw [← hsum]
    apply Finset.sum_lt_sum_of_nonempty hne
    intro i _
    have : (b 0 i : ℝ) = ⌊a i⌋ + 1 := by simp [b]
    rw [this]
    exact one_div_lt_one_div_of_lt (hpos i) (Int.lt_floor_add_one _)
  have hSn : 1 < S n := by
    rw [← hsum]
    apply Finset.sum_lt_sum_of_nonempty hne
    intro i _
    have : (b n i : ℝ) = ⌊a i⌋ := by simp [b]
    rw [this]
    exact one_div_lt_one_div_of_lt (by linarith [hmR i]) (hlt i)
  have hex : ∃ k, 1 < S k := ⟨n, hSn⟩
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k, 1 < S k ∧ ∀ l < k, ¬ 1 < S l :=
    ⟨Nat.find hex, Nat.find_spec hex, fun l hl => Nat.find_min hex hl⟩
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := by
    cases k with
    | zero => exact absurd hk (by linarith)
    | succ l => exact ⟨l, rfl⟩
  have hl : S l ≤ 1 := not_lt.1 (hmin l (Nat.lt_succ_self l))
  have hstep : S (l + 1) - S l ≤ 1 / 2 := by
    have e : S (l + 1) - S l = ∑ i : Fin n, (1 / (b (l + 1) i : ℝ) - 1 / (b l i : ℝ)) := by
      simp only [S, Finset.sum_sub_distrib]
    by_cases hln : l < n
    · rw [e, Finset.sum_eq_single (⟨l, hln⟩ : Fin n)]
      · have h1' : (b (l + 1) ⟨l, hln⟩ : ℝ) = ⌊a ⟨l, hln⟩⌋ := by simp [b]
        have h2' : (b l ⟨l, hln⟩ : ℝ) = ⌊a ⟨l, hln⟩⌋ + 1 := by simp [b]
        rw [h1', h2']
        have h := hmR ⟨l, hln⟩
        generalize (⌊a ⟨l, hln⟩⌋ : ℝ) = m at h
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      · intro i _ hi
        have hil : (i : ℕ) ≠ l := fun h => hi (Fin.ext h)
        have : b (l + 1) i = b l i := by
          simp only [b]; congr 1; simp only [eq_iff_iff]; omega
        rw [this, sub_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [e, Finset.sum_eq_zero]
      · norm_num
      · intro i _
        have : b (l + 1) i = b l i := by
          have := i.2
          simp only [b]; rw [if_pos (by omega), if_pos (by omega)]
        rw [this, sub_self]
  refine ⟨b (l + 1), ?_, ?_, hk, by change S (l + 1) ≤ _; linarith⟩
  · intro i
    have := hm i
    simp only [b]; split_ifs <;> omega
  · intro i
    simp only [b]; split_ifs <;> simp

/-- The bad examples: one number a little below `2`, and `k` equal numbers `2k + 1/2`. -/
lemma lower (C : ℝ) (hC : Works C) (k : ℕ) (hk : 1 ≤ k) :
    1 + (k : ℝ) / (2 * k + 1) ≤ C := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let a : Fin (k + 1) → ℝ := Fin.cons ((4 * k + 1) / (2 * k + 1)) (fun _ => (4 * k + 1) / 2)
  have ha0 : a 0 = (4 * k + 1) / (2 * k + 1) := rfl
  have has : ∀ i : Fin k, a i.succ = (4 * k + 1) / 2 := fun i => rfl
  have f0 : ⌊a 0⌋ = 1 := by
    rw [ha0, Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by positivity)]; linarith
  have fs : ∀ i : Fin k, ⌊a i.succ⌋ = 2 * k := by
    intro i
    rw [has, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have p1 : ∀ i, 0 < a i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [ha0]; positivity
    · rw [has]; positivity
  have p2 : ∀ i, ∀ z : ℤ, a i ≠ z := by
    intro i z hz
    have hf : ⌊a i⌋ = z := by rw [hz]; exact Int.floor_intCast z
    revert hz hf
    refine Fin.cases ?_ (fun i => ?_) i
    · intro hz hf
      rw [f0] at hf
      rw [← hf, ha0, div_eq_iff (by positivity)] at hz
      push_cast at hz
      linarith
    · intro hz hf
      rw [fs] at hf
      rw [← hf, has] at hz
      push_cast at hz
      linarith
  have p3 : ∑ i, 1 / a i = 1 := by
    rw [Fin.sum_univ_succ, ha0]
    simp only [has]
    simp
    field_simp
    ring
  obtain ⟨b, -, hb, h1, h2⟩ := hC (k + 1) (by omega) a p1 p2 p3
  rw [Fin.sum_univ_succ] at h1 h2
  have hs : ∀ i : Fin k, (b i.succ : ℝ) = 2 * k ∨ (b i.succ : ℝ) = 2 * k + 1 := by
    intro i
    rcases hb i.succ with h | h <;> rw [h, fs] <;> push_cast <;> simp
  have hup : ∑ i : Fin k, 1 / (b i.succ : ℝ) ≤ 1 / 2 := by
    calc _ ≤ ∑ i : Fin k, 1 / (2 * (k : ℝ)) := by
          apply Finset.sum_le_sum
          intro i _
          apply one_div_le_one_div_of_le (by positivity)
          rcases hs i with h | h <;> rw [h] <;> linarith
      _ = 1 / 2 := by simp; field_simp
  have hlo : (k : ℝ) / (2 * k + 1) ≤ ∑ i : Fin k, 1 / (b i.succ : ℝ) := by
    calc (k : ℝ) / (2 * k + 1) = ∑ i : Fin k, 1 / (2 * (k : ℝ) + 1) := by
          simp; field_simp
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _
          apply one_div_le_one_div_of_le
          · rcases hs i with h | h <;> rw [h] <;> linarith
          · rcases hs i with h | h <;> rw [h] <;> linarith
  rcases hb 0 with h | h
  · rw [h, f0] at h2
    push_cast at h2
    linarith
  · rw [h, f0] at h1
    push_cast at h1
    linarith

/-- USA TST 2024 Problem 1. The smallest constant `C > 1` such that every list of `n ≥ 2` positive
non-integers `a i` with reciprocal sum `1` can be rounded to positive integers `b i`, each equal to
`⌊a i⌋` or `⌊a i⌋ + 1`, with `1 < ∑ 1 / b i ≤ C` is `C = 3 / 2`. -/
theorem tst2024_p1 : IsLeast {C : ℝ | 1 < C ∧ Works C} (3 / 2) := by
  refine ⟨⟨by norm_num, works_three_halves⟩, ?_⟩
  rintro C ⟨-, hC⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (3 / 2 - C))
  have hd : 0 < 3 / 2 - C := by linarith
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have h := lower C hC k (by exact_mod_cast hk0)
  rw [div_lt_iff₀ hd] at hk
  have h2 : (k : ℝ) / (2 * k + 1) = 1 / 2 - 1 / (2 * (2 * k + 1)) := by field_simp; ring
  have h3 : 1 / (2 * (2 * (k : ℝ) + 1)) < 3 / 2 - C := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

#print axioms tst2024_p1
