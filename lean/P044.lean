import Mathlib

/-- An additive function that never goes down is a straight line through the origin. -/
lemma additive_mono (g : ℝ → ℝ) (hadd : ∀ x y, g (x + y) = g x + g y) (hmono : Monotone g)
    (x : ℝ) : g x = g 1 * x := by
  let G : ℝ →+ ℝ := AddMonoidHom.mk' g hadd
  have hz : ∀ z : ℤ, g z = g 1 * z := by
    intro z
    have h := map_zsmul G z 1
    simp only [zsmul_eq_mul, mul_one] at h
    change g z = z * g 1 at h
    rw [h, mul_comm]
  have hn : ∀ n : ℕ, g (n * x) = n * g x := by
    intro n
    have h := map_nsmul G n x
    simp only [nsmul_eq_mul] at h
    exact h
  have hc : 0 ≤ g 1 := by
    have h0 : g 0 = 0 := map_zero G
    rw [← h0]; exact hmono zero_le_one
  have hb : ∀ n : ℕ, (n : ℝ) * |g x - g 1 * x| ≤ g 1 := by
    intro n
    have h1 := hmono (Int.floor_le ((n : ℝ) * x))
    have h2 := hmono (Int.lt_floor_add_one ((n : ℝ) * x)).le
    rw [hz, hn] at h1
    rw [hadd, hz, hn] at h2
    have h3 := mul_le_mul_of_nonneg_left (Int.floor_le ((n : ℝ) * x)) hc
    have h4 := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one ((n : ℝ) * x)).le hc
    have h5 : (n : ℝ) * |g x - g 1 * x| = |n * (g x - g 1 * x)| := by
      rw [abs_mul, Nat.abs_cast]
    rw [h5, abs_le]
    constructor <;> nlinarith
  by_contra hne
  have hpos : 0 < |g x - g 1 * x| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn'⟩ := exists_nat_gt (g 1 / |g x - g 1 * x|)
  rw [div_lt_iff₀ hpos] at hn'
  exact absurd (hb n) (not_le.2 hn')

/-- USA TST 2012 Problem 2. The functions `f : ℝ → ℝ` with `f (x + y²) = f x + |y f(y)|` for all
real `x, y` are exactly the functions `f x = c x` with a constant `c ≥ 0`. -/
theorem tst2012_p2 (f : ℝ → ℝ) :
    (∀ x y : ℝ, f (x + y ^ 2) = f x + |y * f y|) ↔ ∃ c : ℝ, 0 ≤ c ∧ ∀ x, f x = c * x := by
  constructor
  · intro H
    have hrise : ∀ x h, 0 ≤ h → f (x + h) - f x = f h - f 0 := by
      intro x h hh
      have h1 := H x (√h)
      have h2 := H 0 (√h)
      rw [Real.sq_sqrt hh] at h1 h2
      rw [zero_add] at h2
      linarith
    have hmono : Monotone f := by
      intro x y hxy
      have h1 := H x (√(y - x))
      rw [Real.sq_sqrt (by linarith), add_sub_cancel] at h1
      rw [h1]
      linarith [abs_nonneg (√(y - x) * f (√(y - x)))]
    have hadd : ∀ x y, (f (x + y) - f 0) = (f x - f 0) + (f y - f 0) := by
      intro x y
      rcases le_total 0 y with hy | hy
      · linarith [hrise x y hy]
      · have h1 := hrise (x + y) (-y) (by linarith)
        have h2 := hrise y (-y) (by linarith)
        rw [show x + y + -y = x by ring] at h1
        rw [show y + -y = 0 by ring] at h2
        linarith
    have hlin := additive_mono (fun x => f x - f 0) hadd (fun x y h => by
      have := hmono h; simp only; linarith)
    set c := f 1 - f 0 with hc
    have h1 := H 0 1
    have h2 := H 0 (-1)
    have e1 := hlin (-1)
    norm_num at h1 h2
    have hc0 : 0 ≤ c := by
      have := hmono (zero_le_one : (0 : ℝ) ≤ 1); linarith
    have e2 : |f 1| = c := by linarith
    have e3 : |f (-1)| = c := by linarith
    have hb : f 0 = 0 := by
      have a1 : f 1 ≤ c := e2 ▸ le_abs_self _
      have a2 : -f (-1) ≤ c := e3 ▸ neg_le_abs _
      linarith
    refine ⟨c, hc0, fun x => ?_⟩
    linarith [hlin x]
  · rintro ⟨c, hc, hf⟩ x y
    rw [hf, hf, hf, show y * (c * y) = c * y ^ 2 by ring, abs_of_nonneg (by positivity)]
    ring

#print axioms tst2012_p2
