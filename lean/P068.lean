import Mathlib

open Finset

/-- `S N = 1! + 2! + ... + N!`. -/
def S (N : ℕ) : ℤ := ∑ i ∈ range N, ((i + 1).factorial : ℤ)

/-- Later sums differ from `S N` by a multiple of every `q` dividing `(N + 1)!`. -/
lemma S_sub (q N j : ℕ) (hq : ∀ i, N < i → q ∣ i.factorial) : (q : ℤ) ∣ S (N + j) - S N := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : S (N + (j + 1)) = S (N + j) + ((N + j + 1).factorial : ℤ) := by
      rw [S, ← add_assoc, sum_range_succ]; rfl
    rw [e, show S (N + j) + ((N + j + 1).factorial : ℤ) - S N
      = (S (N + j) - S N) + ((N + j + 1).factorial : ℤ) by ring]
    exact dvd_add ih (by exact_mod_cast hq _ (by omega))

lemma S_ge (N : ℕ) : (N : ℤ) ≤ S N := by
  induction N with
  | zero => simp [S]
  | succ N ih =>
    have e : S (N + 1) = S N + ((N + 1).factorial : ℤ) := by rw [S, sum_range_succ]; rfl
    have : (1 : ℤ) ≤ ((N + 1).factorial : ℤ) := by exact_mod_cast Nat.factorial_pos _
    push_cast; linarith

lemma S_le (N : ℕ) : S (N + 2) ≤ 2 * ((N + 2).factorial : ℤ) := by
  induction N with
  | zero => simp [S, sum_range_succ, Nat.factorial]
  | succ N ih =>
    have e : S (N + 1 + 2) = S (N + 2) + ((N + 3).factorial : ℤ) := by rw [S, sum_range_succ]; rfl
    have h1 : ((N + 3).factorial : ℤ) = (N + 3) * ((N + 2).factorial : ℤ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2 : (0 : ℤ) < ((N + 2).factorial : ℤ) := by exact_mod_cast Nat.factorial_pos _
    have e2 : N + 1 + 2 = N + 3 := rfl
    rw [e, e2, h1]
    nlinarith [(Int.natCast_nonneg N)]

/-- The example. -/
def g (x : ℚ) : ℚ := x * S x.den

lemma g_int (x : ℚ) (N : ℕ) (hN : x.den ≤ N) : ∃ z : ℤ, x * S N - g x = z := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨t, ht⟩ := S_sub x.den x.den j (fun i hi => Nat.dvd_factorial x.den_pos hi.le)
  refine ⟨x.num * t, ?_⟩
  have h1 : x * x.den = x.num := Rat.mul_den_eq_num x
  have h2 : ((S (x.den + j) : ℤ) : ℚ) - S x.den = x.den * t := by exact_mod_cast ht
  rw [g, ← mul_sub, h2, ← mul_assoc, h1]; push_cast; ring

/-- USA TST 2015 Problem 4. Let `f : ℚ → ℚ` be such that `f (x + y) - f x - f y` is an integer for
all rational `x, y`. Must there be a constant `c` such that `f x - c x` is an integer for every
rational `x`? The answer is no, even if `c` is allowed to be any real number. -/
theorem tst2015_p4 :
    ¬ ∀ f : ℚ → ℚ, (∀ x y : ℚ, ∃ z : ℤ, f (x + y) - f x - f y = z) →
      ∃ c : ℝ, ∀ x : ℚ, ∃ z : ℤ, (f x : ℝ) - c * x = z := by
  intro H
  obtain ⟨c, hc⟩ := H g (fun x y => by
    let N := max (x + y).den (max x.den y.den)
    obtain ⟨z1, h1⟩ := g_int (x + y) N (le_max_left _ _)
    obtain ⟨z2, h2⟩ := g_int x N (le_trans (le_max_left _ _) (le_max_right _ _))
    obtain ⟨z3, h3⟩ := g_int y N (le_trans (le_max_right _ _) (le_max_right _ _))
    exact ⟨z2 + z3 - z1, by push_cast; linarith⟩)
  -- step 4: `c` is an integer
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c = k := by
    obtain ⟨z, hz⟩ := hc 1
    have h1 : g 1 = 1 := by simp [g, S]
    rw [h1] at hz
    exact ⟨1 - z, by push_cast at hz ⊢; linarith⟩
  subst hk
  -- steps 5 to 7
  have hbig : ∀ n : ℕ, S (n + 2) ≤ |k| := by
    intro n
    set F := (n + 3).factorial with hF
    have hF0 : 0 < F := Nat.factorial_pos _
    have hdvd : (F : ℤ) ∣ S F - k := by
      obtain ⟨z, hz⟩ := hc (1 / F)
      have hden : ((1 : ℚ) / F).den = F := by
        rw [one_div, Rat.inv_natCast_den]; exact ite_eq_right hF0.ne'
      refine ⟨z, ?_⟩
      have hF' : (F : ℝ) ≠ 0 := by exact_mod_cast hF0.ne'
      rw [g, hden] at hz
      push_cast at hz
      have h3 : ((S F : ℤ) : ℝ) - k = F * z := by rw [← hz]; field_simp
      exact_mod_cast h3
    have hS : (F : ℤ) ∣ S F - S (n + 2) := by
      have hle : n + 2 ≤ F := le_trans (by omega) (Nat.self_le_factorial (n + 3))
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
      have := S_sub F (n + 2) j (fun i hi => Nat.factorial_dvd_factorial (by omega))
      rwa [← hj] at this
    obtain ⟨t, ht⟩ : (F : ℤ) ∣ k - S (n + 2) := by
      have := dvd_sub hS hdvd
      rwa [show S F - S (n + 2) - (S F - k) = k - S (n + 2) by ring] at this
    have h2S : 2 * S (n + 2) ≤ F := by
      rcases n with _ | n
      · simp [S, sum_range_succ, hF, Nat.factorial]
      · have h1 := S_le (n + 1)
        have h2 : (F : ℤ) = (n + 4) * ((n + 1 + 2).factorial : ℤ) := by
          rw [hF, Nat.factorial_succ (n + 1 + 2)]; push_cast; ring
        have h3 : (0 : ℤ) < ((n + 1 + 2).factorial : ℤ) := by exact_mod_cast Nat.factorial_pos _
        rw [h2]; nlinarith [(Int.natCast_nonneg n)]
    have hFZ : (0 : ℤ) < F := by exact_mod_cast hF0
    have hS0 := S_ge (n + 2)
    rcases lt_trichotomy t 0 with h | h | h
    · have : (F : ℤ) * t ≤ -F := by nlinarith
      have := neg_abs_le k
      linarith
    · rw [h, mul_zero] at ht
      have := le_abs_self k
      linarith
    · have : 0 ≤ (F : ℤ) * t := by positivity
      have := le_abs_self k
      linarith
  -- step 8
  have h1 := hbig k.natAbs
  have h2 := S_ge (k.natAbs + 2)
  push_cast at h2
  linarith

#print axioms tst2015_p4
