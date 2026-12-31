import Mathlib

open Finset

/-- A path that never falls by more than one per step visits every height on its way down. -/
lemma visits (s : ℕ → ℤ) (n : ℕ) (hs : ∀ j < n, s j - 1 ≤ s (j + 1)) :
    ∀ d i, i + d ≤ n → ∀ t, s (i + d) ≤ t → t ≤ s i → ∃ j, i ≤ j ∧ j ≤ i + d ∧ s j = t := by
  intro d
  induction d with
  | zero => intro i _ t h1 h2; exact ⟨i, le_rfl, by omega, le_antisymm (by simpa using h1) h2⟩
  | succ d ih =>
    intro i hi t h1 h2
    by_cases h : s (i + d) ≤ t
    · obtain ⟨j, a, b, c⟩ := ih i (by omega) t h h2
      exact ⟨j, a, by omega, c⟩
    · have := hs (i + d) (by omega)
      have e : i + (d + 1) = i + d + 1 := by ring
      rw [e] at h1
      exact ⟨i + d + 1, by omega, by omega, by omega⟩

/-- For n ≥ 4 some block of at least two neighbors has mean exactly 2. -/
lemma block_mean_two (n : ℕ) (hn : 4 ≤ n) (a : ℕ → ℤ) (ha : ∀ i < n, 1 ≤ a i)
    (hsum : ∑ i ∈ range n, a i = 2 * n - 1) :
    ∃ i j, i + 2 ≤ j ∧ j ≤ n ∧ ∑ k ∈ Ico i j, a k = 2 * ((j : ℤ) - i) := by
  set s : ℕ → ℤ := fun j => ∑ k ∈ range j, a k - 2 * j with hsdef
  have step : ∀ j, s (j + 1) = s j + a j - 2 := by
    intro j; simp only [hsdef, sum_range_succ]; push_cast; ring
  have s0 : s 0 = 0 := by simp [hsdef]
  have sn : s n = -1 := by simp only [hsdef, hsum]; ring
  have hs : ∀ j < n, s j - 1 ≤ s (j + 1) := fun j hj => by
    have := ha j hj; rw [step]; omega
  have fin : ∀ i j, i + 2 ≤ j → j ≤ n → s i = s j →
      ∃ i j, i + 2 ≤ j ∧ j ≤ n ∧ ∑ k ∈ Ico i j, a k = 2 * ((j : ℤ) - i) := by
    intro i j h1 h2 h3
    refine ⟨i, j, h1, h2, ?_⟩
    rw [sum_Ico_eq_sub _ (by omega : i ≤ j)]
    simp only [hsdef] at h3
    linarith
  by_cases up : ∃ i < n, s i < s (i + 1)
  · obtain ⟨i, hi, hup⟩ := up
    by_cases ht : 1 ≤ s (i + 1)
    · obtain ⟨j, h1, h2, h3⟩ := visits s n hs (n - (i + 1)) (i + 1) (by omega) 0
        (by rw [show i + 1 + (n - (i + 1)) = n by omega, sn]; norm_num) (by omega)
      have : j ≠ i + 1 := by rintro rfl; omega
      exact fin 0 j (by omega) (by omega) (by rw [s0, h3])
    · obtain ⟨j, h1, h2, h3⟩ := visits s n hs i 0 (by omega) (s (i + 1))
        (by simpa using hup.le) (by rw [s0]; omega)
      have : j ≠ i := by rintro rfl; omega
      exact fin j (i + 1) (by omega) (by omega) h3
  · push Not at up
    have mono : ∀ d i, i + d ≤ n → s (i + d) ≤ s i := by
      intro d
      induction d with
      | zero => intro i _; simp
      | succ d ih =>
        intro i h
        have h1 := ih i (by omega)
        have h2 := up (i + d) (by omega)
        rw [show i + (d + 1) = i + d + 1 by ring]; omega
    -- among heights 0, …, 4 only the values 0 and -1 are possible, so one repeats two steps later
    have rng : ∀ i ≤ n, -1 ≤ s i ∧ s i ≤ 0 := by
      intro i hi
      have h1 := mono (n - i) i (by omega)
      have h2 := mono i 0 (by omega)
      rw [show i + (n - i) = n by omega, sn] at h1
      rw [Nat.zero_add, s0] at h2
      exact ⟨h1, h2⟩
    have m02 := mono 2 0 (by omega)
    have m24 := mono 2 2 (by omega)
    have r0 := rng 0 (by omega)
    have r2 := rng 2 (by omega)
    have r4 := rng 4 (by omega)
    norm_num at m02 m24
    by_cases h : s 0 = s 2
    · exact fin 0 2 (by omega) (by omega) h
    · exact fin 2 4 (by omega) (by omega) (by omega)

/-- USA TST 2012 Problem 7. Rows of n ≥ 2 positive integers with sum 2n - 1 always contain a block
of at least two consecutive terms with integer mean exactly when n ≥ 4. -/
theorem tst2012_p7 (n : ℕ) (hn : 2 ≤ n) :
    (∀ a : ℕ → ℤ, (∀ i < n, 1 ≤ a i) → ∑ i ∈ range n, a i = 2 * n - 1 →
      ∃ i j : ℕ, i + 2 ≤ j ∧ j ≤ n ∧ ((j : ℤ) - i) ∣ ∑ k ∈ Ico i j, a k) ↔ 4 ≤ n := by
  constructor
  · intro H
    by_contra h
    have : n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl
    · obtain ⟨i, j, h1, h2, h3⟩ := H (fun k => if k = 0 then 1 else 2)
        (by intro i _; split_ifs <;> norm_num) (by simp [sum_range_succ])
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 2 := by omega
      norm_num [sum_Ico_eq_sum_range, sum_range_succ] at h3
    · obtain ⟨i, j, h1, h2, h3⟩ := H (fun k => if k = 1 then 1 else 2)
        (by intro i _; split_ifs <;> norm_num) (by simp [sum_range_succ])
      have : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num [sum_Ico_eq_sum_range, sum_range_succ] at h3
  · intro h a ha hs
    obtain ⟨i, j, h1, h2, h3⟩ := block_mean_two n h a ha hs
    exact ⟨i, j, h1, h2, by rw [h3]; exact Dvd.intro_left 2 rfl⟩

#print axioms tst2012_p7
