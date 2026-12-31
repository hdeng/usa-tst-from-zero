import Mathlib

/-- USA TST 2024 Problem 6. The functions `f : ℝ → ℝ` with
`f (x f(y)) + f(y) = f(x + y) + f(xy)` for all real `x, y` are exactly the constant functions and
`f x = x + 1`. -/
theorem tst2024_p6 (f : ℝ → ℝ) :
    (∀ x y : ℝ, f (x * f y) + f y = f (x + y) + f (x * y)) ↔
      (∃ k : ℝ, ∀ x, f x = k) ∨ ∀ x, f x = x + 1 := by
  constructor
  swap
  · rintro (⟨k, hk⟩ | h) x y
    · simp only [hk]
    · simp only [h]; ring
  intro P
  by_cases hconst : ∃ k : ℝ, ∀ x, f x = k
  · exact Or.inl hconst
  right
  -- step 1: `f` has no period except `0`
  have hper : ∀ d : ℝ, (∀ t, f (t + d) = f t) → d = 0 := by
    intro d hd
    by_contra hne
    apply hconst
    refine ⟨f 0, fun x => ?_⟩
    have h1 := P (x / d) (0 + d)
    have h2 := P (x / d) 0
    rw [hd 0, show x / d + (0 + d) = (x / d + 0) + d by ring, hd] at h1
    rw [show x / d * (0 + d) = x by field_simp; ring] at h1
    rw [mul_zero] at h2
    linarith
  -- step 2
  have h0 : f 0 = 1 := by
    have hc : ∀ x, f (f 0 * x) = f x := by
      intro x
      have := P x 0
      rw [add_zero, mul_zero, mul_comm x] at this
      linarith
    have h1 : ∀ x y, f (f 0 * x + y) = f (x + y) := by
      intro x y
      have h2 := P (f 0 * x) y
      have h3 := P x y
      rw [show f 0 * x * f y = f 0 * (x * f y) by ring, hc,
        show f 0 * x * y = f 0 * (x * y) by ring, hc] at h2
      linarith
    have h4 := hper (f 0 - 1) (fun t => by
      have := h1 1 (t - 1)
      rw [show f 0 * 1 + (t - 1) = t + (f 0 - 1) by ring, show 1 + (t - 1) = t by ring] at this
      exact this)
    linarith
  -- step 3
  have h3 : ∀ y, f (f y) = f (y + 1) := by
    intro y
    have := P 1 y
    rw [one_mul, one_mul, add_comm 1 y] at this
    linarith
  -- step 4
  have h4 : ∀ x y, f (f x + y) = f (f y + x) := by
    have aux : ∀ x y, f (f x + y) = f (f x * f y) + f x + f y - f (x + y) - f (x * y) := by
      intro x y
      have e1 := P (f x) y
      have e2 := P y x
      rw [mul_comm (f x) y] at e1
      rw [add_comm y x, mul_comm y x] at e2
      linarith
    intro x y
    rw [aux x y, aux y x, mul_comm (f y), add_comm y x, mul_comm y x]; ring
  -- step 5
  have h5 : ∀ y, f (y + 1) = f y + 1 := by
    intro y
    have key : ∀ z, f (z + f (y + 1)) = f (z + (f y + 1)) := by
      intro z
      calc f (z + f (y + 1)) = f (f z + (y + 1)) := by rw [add_comm, h4]
        _ = f (f (f z + y)) := by rw [h3]; ring_nf
        _ = f (f (f y + z)) := by rw [h4]
        _ = f (z + (f y + 1)) := by rw [h3]; ring_nf
    have := hper (f (y + 1) - (f y + 1)) (fun t => by
      have := key (t - (f y + 1))
      rw [show t - (f y + 1) + f (y + 1) = t + (f (y + 1) - (f y + 1)) by ring,
        show t - (f y + 1) + (f y + 1) = t by ring] at this
      exact this)
    linarith
  -- steps 6 to 9: `g = f - 1` is additive
  have h7 : ∀ x, f (2 * x) = 2 * f x - 1 := by
    intro x
    have := P x 1
    rw [mul_one, h5, show f 1 = 2 by have := h5 0; rw [zero_add, h0] at this; linarith,
      mul_comm x 2] at this
    linarith
  have h8 : ∀ x y, f y + f (2 * x + y) = 2 * f (x + y) := by
    intro x y
    have e1 := P (2 * x) y
    have e2 := P x y
    rw [show 2 * x * f y = 2 * (x * f y) by ring, h7, show 2 * x * y = 2 * (x * y) by ring, h7] at e1
    linarith
  have h9 : ∀ s t, f (s + t) = f s + f t - 1 := by
    intro s t
    have e1 := h8 ((s - t) / 2) t
    rw [show 2 * ((s - t) / 2) + t = s by ring, show (s - t) / 2 + t = (s + t) / 2 by ring] at e1
    have e2 := h7 ((s + t) / 2)
    rw [show 2 * ((s + t) / 2) = s + t by ring] at e2
    linarith
  -- steps 10 and 11
  intro y
  by_contra hne
  apply hconst
  refine ⟨1, fun w => ?_⟩
  have hd : f y - 1 - y ≠ 0 := fun h => hne (by linarith)
  have e1 := P (w / (f y - 1 - y)) y
  set x := w / (f y - 1 - y) with hx
  have e2 : x * f y = (w + x * y) + x := by
    have : x * (f y - 1 - y) = w := by rw [hx]; field_simp
    linarith
  rw [e2, h9, h9, h9 x y] at e1
  linarith

#print axioms tst2024_p6
