import Mathlib

open Finset

/-- Steps 1 to 4: a bounded function that is the average of its two parents and whose sums along
diagonals are at most `1` is never positive. -/
lemma tilt_nonpos (D : ℤ → ℤ → ℝ) (hD : ∀ x y, D x y = (D (x - 1) y + D x (y - 1)) / 2)
    (hb : ∀ x y, D x y ≤ 1)
    (hsum : ∀ (m : ℕ) (x y : ℤ), ∑ i ∈ range (m + 1), D (x + i) (y - i) ≤ 1) (x0 y0 : ℤ) :
    D x0 y0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  set V : Set ℝ := Set.range fun p : ℤ × ℤ => D p.1 p.2 with hV
  have hbdd : BddAbove V := ⟨1, by rintro _ ⟨p, rfl⟩; exact hb _ _⟩
  have hne : V.Nonempty := ⟨_, (0, 0), rfl⟩
  set M := sSup V with hM
  have hle : ∀ x y, D x y ≤ M := fun x y => le_csSup hbdd ⟨(x, y), rfl⟩
  have hM0 : 0 < M := hpos.trans_le (hle x0 y0)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / M)
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨_, ⟨⟨x, y⟩, rfl⟩, hp⟩ := exists_lt_of_lt_csSup hne
    (show M - M / (2 * 2 ^ m) < sSup V by rw [← hM]; have : 0 < M / (2 * 2 ^ m) := by positivity
                                          linarith)
  simp only at hp
  -- step 2
  have hrow : ∀ k : ℕ, ∀ i : ℕ, i ≤ k → M - 2 ^ k * (M / (2 * 2 ^ m)) < D (x - i) (y - (k - i)) := by
    intro k
    induction k with
    | zero => intro i hi; obtain rfl : i = 0 := by omega
              simpa using hp
    | succ k ih =>
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · have h1 := ih 0 (Nat.zero_le _)
        rw [hD] at h1
        have h3 := hle (x - ((0 : ℕ) : ℤ) - 1) (y - ((k : ℤ) - ((0 : ℕ) : ℤ)))
        simp only [Nat.cast_zero, sub_zero] at h1 h3 ⊢
        have e : y - (k : ℤ) - 1 = y - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e] at h1
        rw [pow_succ]; linarith
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have h1 := ih j (by omega)
        rw [hD] at h1
        have h3 := hle (x - (j : ℤ)) (y - ((k : ℤ) - (j : ℤ)) - 1)
        have e1 : x - (j : ℤ) - 1 = x - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
        have e2 : y - ((k : ℤ) - (j : ℤ)) = y - (((k + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) := by push_cast; ring
        rw [e1] at h1
        rw [← e2, pow_succ]; linarith
  -- step 3
  have hhalf : M - 2 ^ m * (M / (2 * 2 ^ m)) = M / 2 := by field_simp; ring
  have h3 : ∑ i ∈ range (m + 1), M / 2 ≤ ∑ i ∈ range (m + 1), D (x - m + i) (y - i) := by
    apply sum_le_sum
    intro i hi
    have hi := mem_range.1 hi
    have h4 := hrow m (m - i) (by omega)
    rw [hhalf, Nat.cast_sub (by omega)] at h4
    rw [show x - (m : ℤ) + i = x - ((m : ℤ) - i) by ring, show y - (i : ℤ) = y - ((m : ℤ) - ((m : ℤ) - i)) by ring]
    exact h4.le
  have h4 := h3.trans (hsum m (x - m) y)
  rw [sum_const, card_range, nsmul_eq_mul] at h4
  rw [div_lt_iff₀ hM0] at hm
  push_cast at h4
  nlinarith

/-- USA TST 2018 Problem 2. The functions `f : ℤ² → [0, 1]` with
`f(x, y) = (f(x - 1, y) + f(x, y - 1)) / 2` for all integers `x, y` are exactly the constant
functions with a value in `[0, 1]`. -/
theorem tst2018_p2 (f : ℤ × ℤ → ℝ) :
    ((∀ p, f p ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ x y : ℤ, f (x, y) = (f (x - 1, y) + f (x, y - 1)) / 2) ↔
      ∃ c ∈ Set.Icc (0 : ℝ) 1, ∀ p, f p = c := by
  constructor
  · rintro ⟨h01, hf⟩
    have htel : ∀ (m : ℕ) (x y : ℤ), ∑ i ∈ range m, (f (x + i, y - i) - f (x + i + 1, y - i - 1))
        = f (x, y) - f (x + m, y - m) := by
      intro m x y
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, ih]; push_cast
        rw [← add_assoc, ← sub_sub]; ring
    have h1 : ∀ x y, f (x, y) - f (x + 1, y - 1) ≤ 0 := by
      apply tilt_nonpos (fun x y => f (x, y) - f (x + 1, y - 1))
      · intro x y
        rw [hf x y, hf (x + 1) (y - 1)]
        rw [show x - 1 + 1 = x by ring, show x + 1 - 1 = x by ring]; ring
      · intro x y
        have := (h01 (x, y)).2; have := (h01 (x + 1, y - 1)).1
        linarith
      · intro m x y
        rw [htel]
        have := (h01 (x, y)).2; have := (h01 (x + (m + 1 : ℕ), y - (m + 1 : ℕ))).1
        linarith
    have h2 : ∀ x y, f (x + 1, y - 1) - f (x, y) ≤ 0 := by
      apply tilt_nonpos (fun x y => f (x + 1, y - 1) - f (x, y))
      · intro x y
        rw [hf x y, hf (x + 1) (y - 1)]
        rw [show x - 1 + 1 = x by ring, show x + 1 - 1 = x by ring]; ring
      · intro x y
        have := (h01 (x, y)).1; have := (h01 (x + 1, y - 1)).2
        linarith
      · intro m x y
        have h3 := htel (m + 1) x y
        have h4 : ∑ i ∈ range (m + 1), (f (x + i + 1, y - i - 1) - f (x + i, y - i))
            = -∑ i ∈ range (m + 1), (f (x + i, y - i) - f (x + i + 1, y - i - 1)) := by
          rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
        rw [h4, h3]
        have := (h01 (x, y)).1; have := (h01 (x + (m + 1 : ℕ), y - (m + 1 : ℕ))).2
        linarith
    -- step 5
    have h3 : ∀ x y, f (x + 1, y - 1) = f (x, y) := fun x y => by linarith [h1 x y, h2 x y]
    have hy : ∀ x y, f (x, y) = f (x, y - 1) := by
      intro x y
      have := h3 (x - 1) y
      rw [show x - 1 + 1 = x by ring] at this
      have := hf x y
      linarith
    have hx : ∀ x y, f (x, y) = f (x - 1, y) := by
      intro x y
      have := hf x y; have := hy x y
      linarith
    have hy0 : ∀ x y, f (x, y) = f (x, 0) := by
      intro x y
      induction y using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [hy, add_sub_cancel_right, ih]
      | pred n ih => rw [← hy, ih]
    have hx0 : ∀ x y, f (x, y) = f (0, y) := by
      intro x y
      induction x using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [hx, add_sub_cancel_right, ih]
      | pred n ih => rw [← hx, ih]
    exact ⟨f (0, 0), h01 _, fun p => by rw [show p = (p.1, p.2) from rfl, hy0, hx0]⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨fun p => by rw [h]; exact hc, fun x y => by rw [h, h, h]; ring⟩

#print axioms tst2018_p2
