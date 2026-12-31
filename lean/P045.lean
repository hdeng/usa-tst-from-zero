import Mathlib

/-- The step that turns one solution into a larger one keeps the value of the form. -/
lemma step (a b c : ℤ) :
    (a + 2 * b + 2 * c) ^ 3 + 2 * (a + b + 2 * c) ^ 3 + 4 * (a + b + c) ^ 3
      - 6 * (a + 2 * b + 2 * c) * (a + b + 2 * c) * (a + b + c)
      = a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c := by ring

/-- USA TST 2012 Problem 3. Yes: there are integers `a, b, c > 2010` with
`a³ + 2b³ + 4c³ = 6abc + 1`. -/
theorem tst2012_p3 : ∃ a b c : ℤ, 2010 < a ∧ 2010 < b ∧ 2010 < c ∧
    a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 = 6 * a * b * c + 1 := by
  refine ⟨4159, 3301, 2620, by norm_num, by norm_num, by norm_num, ?_⟩
  have h := step 1081 858 681
  have h1 := step 281 223 177
  have h2 := step 73 58 46
  have h3 := step 19 15 12
  have h4 := step 5 4 3
  have h5 := step 1 1 1
  norm_num at h h1 h2 h3 h4 h5 ⊢

#print axioms tst2012_p3
