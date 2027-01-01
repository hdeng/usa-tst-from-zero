import Mathlib

/-- USA TST 2008 Problem 5. Two sequences of integers `a_1, a_2, ...` and `b_1, b_2, ...` satisfy
`(a_n - a_(n-1))(a_n - a_(n-2)) + (b_n - b_(n-1))(b_n - b_(n-2)) = 0` for each integer `n > 2`.
Then there is a positive integer `k` with `a_k = a_(k+2008)`. (The sequences are functions on the
natural numbers of which only the values at `1, 2, 3, ...` are used.) -/
theorem tst2008_p5 (a b : ℕ → ℤ)
    (h : ∀ n : ℕ, 2 < n → (a n - a (n - 1)) * (a n - a (n - 2)) + (b n - b (n - 1)) * (b n - b (n - 2)) = 0) :
    ∃ k : ℕ, 0 < k ∧ a k = a (k + 2008) := by
  -- the squared steps, and the squared gaps between points two apart
  let s : ℕ → ℤ := fun n => (a (n + 1) - a n) ^ 2 + (b (n + 1) - b n) ^ 2
  have hs0 : ∀ n, 0 ≤ s n := fun n => by positivity
  have hgap : ∀ n, 1 ≤ n → (a (n + 2) - a n) ^ 2 + (b (n + 2) - b n) ^ 2 = s n - s (n + 1) := by
    intro n hn
    have h1 := h (n + 2) (by omega)
    rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at h1
    show _ = ((a (n + 1) - a n) ^ 2 + (b (n + 1) - b n) ^ 2) - ((a (n + 2) - a (n + 1)) ^ 2 + (b (n + 2) - b (n + 1)) ^ 2)
    linear_combination 2 * h1
  -- the squared steps never grow, so they reach their least value `s N` and stay there
  have hex : ∃ v : ℕ, ∃ n, 1 ≤ n ∧ (s n).toNat = v := ⟨_, 1, le_rfl, rfl⟩
  classical
  obtain ⟨N, hN, hv⟩ := Nat.find_spec hex
  have hmin : ∀ n, 1 ≤ n → s N ≤ s n := by
    intro n hn
    have h1 := Nat.find_min' hex ⟨n, hn, rfl⟩
    rw [← hv] at h1
    have := hs0 n; have := hs0 N; omega
  have hle : ∀ j, s (N + j) ≤ s N := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have h1 := hgap (N + j) (by omega)
      have h2 : 0 ≤ (a (N + j + 2) - a (N + j)) ^ 2 + (b (N + j + 2) - b (N + j)) ^ 2 := by positivity
      rw [← add_assoc]; linarith
  have hstep : ∀ j, a (N + j + 2) = a (N + j) := by
    intro j
    have h1 := hgap (N + j) (by omega)
    have h2 := hmin (N + j + 1) (by omega)
    have h3 := hle j
    have h4 : (a (N + j + 2) - a (N + j)) ^ 2 = 0 := by
      have := sq_nonneg (a (N + j + 2) - a (N + j))
      have := sq_nonneg (b (N + j + 2) - b (N + j))
      linarith
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h4)
  have hall : ∀ r, a (N + 2 * r) = a N := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [← ih, ← hstep (2 * r)]; congr 1
  exact ⟨N, hN, (hall 1004).symm⟩

#print axioms tst2008_p5
