import Mathlib

/-- The inequality of the problem in the form used below: the chord with middle `m` and half
width `h`, moved up to the graph point over `m`, stays above the graph. -/
lemma slide (f : ℝ → ℝ)
    (H : ∀ x y z : ℝ, x < y → y < z →
      f y - ((z - y) / (z - x) * f x + (y - x) / (z - x) * f z) ≤
        f ((x + z) / 2) - (f x + f z) / 2)
    (m h s : ℝ) (h1 : -h < s) (h2 : s < h) :
    2 * h * (f (m + s) - f m) ≤ (f (m + h) - f (m - h)) * s := by
  have h0 : 0 < h := by linarith
  have := H (m - h) (m + s) (m + h) (by linarith) (by linarith)
  rw [show (m - h + (m + h)) / 2 = m by ring, show m + h - (m + s) = h - s by ring,
    show m + h - (m - h) = 2 * h by ring, show m + s - (m - h) = h + s by ring] at this
  have e : 2 * h * ((h - s) / (2 * h) * f (m - h) + (h + s) / (2 * h) * f (m + h))
      = (h - s) * f (m - h) + (h + s) * f (m + h) := by field_simp
  have h3 := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 2 * h)
  rw [mul_sub, e] at h3
  linarith

/-- All chords with the same middle are parallel. -/
lemma parallel (f : ℝ → ℝ)
    (S : ∀ m h s : ℝ, -h < s → s < h → 2 * h * (f (m + s) - f m) ≤ (f (m + h) - f (m - h)) * s)
    (m h h' : ℝ) (hh : 0 < h) (hh' : 0 < h') :
    (f (m + h) - f (m - h)) * h' = (f (m + h') - f (m - h')) * h := by
  -- `K t` measures the kink at `m`
  let K : ℝ → ℝ := fun t => (2 * f m - f (m - t) - f (m + t)) / t
  have hK3 : ∀ t, 0 < t → K t ≤ 3 / 5 * K (3 * t) := by
    intro t ht
    have a1 := S (m - t) (2 * t) t (by linarith) (by linarith)
    have a2 := S (m + t) (2 * t) (-t) (by linarith) (by linarith)
    rw [show m - t + t = m by ring, show m - t + 2 * t = m + t by ring,
      show m - t - 2 * t = m - 3 * t by ring] at a1
    rw [show m + t + -t = m by ring, show m + t + 2 * t = m + 3 * t by ring,
      show m + t - 2 * t = m - t by ring] at a2
    have b1 : 4 * (f m - f (m - t)) ≤ f (m + t) - f (m - 3 * t) := by
      have : t * (4 * (f m - f (m - t))) ≤ t * (f (m + t) - f (m - 3 * t)) := by linarith
      exact le_of_mul_le_mul_left this ht
    have b2 : 4 * (f m - f (m + t)) ≤ -(f (m + 3 * t) - f (m - t)) := by
      have : t * (4 * (f m - f (m + t))) ≤ t * -(f (m + 3 * t) - f (m - t)) := by linarith
      exact le_of_mul_le_mul_left this ht
    simp only [K]
    rw [show 3 / 5 * ((2 * f m - f (m - 3 * t) - f (m + 3 * t)) / (3 * t))
      = ((2 * f m - f (m - 3 * t) - f (m + 3 * t)) / 5) / t by field_simp]
    apply div_le_div_of_nonneg_right _ ht.le
    linarith
  have hKn : ∀ (n : ℕ) (T : ℝ), 0 < T → K (T / 3 ^ n) ≤ (3 / 5) ^ n * K T := by
    intro n
    induction n with
    | zero => intro T _; simp
    | succ n ih =>
      intro T hT
      calc K (T / 3 ^ (n + 1)) ≤ 3 / 5 * K (3 * (T / 3 ^ (n + 1))) := hK3 _ (by positivity)
        _ = 3 / 5 * K (T / 3 ^ n) := by congr 2; rw [pow_succ]; field_simp
        _ ≤ 3 / 5 * ((3 / 5) ^ n * K T) := by linarith [ih T hT]
        _ = _ := by ring
  -- each chord slope lies between the two one-sided slopes at distance `t`
  have hbet : ∀ g t, 0 < t → t < g →
      (f (m + t) - f m) / t ≤ (f (m + g) - f (m - g)) / (2 * g) ∧
      (f (m + g) - f (m - g)) / (2 * g) ≤ (f m - f (m - t)) / t := by
    intro g t ht htg
    have hg : 0 < g := by linarith
    have a1 := S m g t (by linarith) htg
    have a2 := S m g (-t) (by linarith) (by linarith)
    rw [← sub_eq_add_neg] at a2
    constructor
    · rw [div_le_div_iff₀ ht (by positivity)]; linarith
    · rw [div_le_div_iff₀ (by positivity) ht]; linarith
  have hclose : ∀ n : ℕ, |(f (m + h) - f (m - h)) / (2 * h) - (f (m + h') - f (m - h')) / (2 * h')|
      ≤ (3 / 5) ^ n * K (min h h' / 2) := by
    intro n
    have hT : 0 < min h h' / 2 := by have := lt_min hh hh'; linarith
    set t := min h h' / 2 / 3 ^ n with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t < min h h' := by
      have : t ≤ min h h' / 2 := div_le_self hT.le (one_le_pow₀ (by norm_num))
      linarith
    obtain ⟨c1, c2⟩ := hbet h t ht0 (lt_of_lt_of_le ht1 (min_le_left _ _))
    obtain ⟨c3, c4⟩ := hbet h' t ht0 (lt_of_lt_of_le ht1 (min_le_right _ _))
    refine le_trans ?_ (hKn n _ hT)
    have e : K t = (f m - f (m - t)) / t - (f (m + t) - f m) / t := by
      simp only [K]; ring
    rw [← ht, e, abs_le]
    constructor <;> linarith
  have hlim : Filter.Tendsto (fun n : ℕ => (3 / 5 : ℝ) ^ n * K (min h h' / 2)) Filter.atTop
      (nhds (0 * K (min h h' / 2))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  have h0 := ge_of_tendsto' hlim hclose
  rw [zero_mul] at h0
  have h1 := abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))
  have h2 := sub_eq_zero.1 h1
  rw [div_eq_div_iff (by positivity) (by positivity)] at h2
  linarith

/-- USA TST 2021 Problem 3. The functions `f : ℝ → ℝ` such that for all real `x < y < z`
`f(y) - ((z-y)/(z-x) f(x) + (y-x)/(z-x) f(z)) ≤ f((x+z)/2) - (f(x)+f(z))/2`
are exactly the functions `f(x) = a x² + b x + c` with `a ≤ 0` (straight lines included). -/
theorem tst2021_p3 (f : ℝ → ℝ) :
    (∀ x y z : ℝ, x < y → y < z →
      f y - ((z - y) / (z - x) * f x + (y - x) / (z - x) * f z) ≤
        f ((x + z) / 2) - (f x + f z) / 2) ↔
      ∃ a b c : ℝ, a ≤ 0 ∧ ∀ x, f x = a * x ^ 2 + b * x + c := by
  constructor
  · intro H
    have par := parallel f (slide f H)
    -- step 6: subtract the parabola through the points over `-1, 0, 1`
    set a := (f 1 + f (-1)) / 2 - f 0 with ha
    set b := (f 1 - f (-1)) / 2 with hb
    let d : ℝ → ℝ := fun x => f x - (a * x ^ 2 + b * x + f 0)
    have dpar : ∀ m h h' : ℝ, 0 < h → 0 < h' →
        (d (m + h) - d (m - h)) * h' = (d (m + h') - d (m - h')) * h := by
      intro m h h' hh hh'
      have := par m h h' hh hh'
      simp only [d]; linear_combination this
    have flat : ∀ m h' : ℝ, 0 < h' → d (m + h') = d (m - h') → ∀ h, d (m + h) = d (m - h) := by
      intro m h' hh' he
      have hpos : ∀ h, 0 < h → d (m + h) = d (m - h) := by
        intro h hh
        have := dpar m h h' hh hh'
        rw [he, sub_self, zero_mul] at this
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hh'.ne')
      intro h
      rcases lt_trichotomy h 0 with h1 | h1 | h1
      · have := hpos (-h) (by linarith)
        rw [← sub_eq_add_neg, sub_neg_eq_add] at this
        exact this.symm
      · rw [h1, add_zero, sub_zero]
      · exact hpos h h1
    have d0 : d 0 = 0 := by simp only [d]; ring
    have d1 : d 1 = 0 := by simp only [d, ha, hb]; ring
    have dm : d (-1) = 0 := by simp only [d, ha, hb]; ring
    -- step 7: two mirror symmetries
    have s1 : ∀ s, d (-s) = d s := by
      intro s
      have := flat 0 1 one_pos (by rw [zero_add, zero_sub, d1, dm]) s
      rw [zero_add, zero_sub] at this
      exact this.symm
    have s2 : ∀ s, d (1 - s) = d s := by
      intro s
      have := flat (1 / 2) (1 / 2) (by norm_num) (by norm_num [d0, d1]) (1 / 2 - s)
      rw [show (1 : ℝ) / 2 + (1 / 2 - s) = 1 - s by ring,
        show (1 : ℝ) / 2 - (1 / 2 - s) = s by ring] at this
      exact this
    -- step 8: `d` has period `1`, so every chord is flat
    have s3 : ∀ s, d (s + 1) = d s := by
      intro s
      rw [show s + 1 = 1 - -s by ring, s2, s1]
    have hd : ∀ x, d x = 0 := by
      intro x
      have := flat (x / 2) (1 / 2) (by norm_num)
        (by rw [show x / 2 + 1 / 2 = (x / 2 - 1 / 2) + 1 by ring, s3]) (x / 2)
      rw [show x / 2 + x / 2 = x by ring, sub_self, d0] at this
      exact this
    refine ⟨a, b, f 0, ?_, fun x => by have := hd x; simp only [d] at this; linarith⟩
    have := H (-1) (1 / 2) 1 (by norm_num) (by norm_num)
    have e : f (1 / 2) = a * (1 / 2) ^ 2 + b * (1 / 2) + f 0 := by
      have := hd (1 / 2); simp only [d] at this; linarith
    rw [e] at this
    norm_num at this
    linarith
  · rintro ⟨a, b, c, ha, hf⟩ x y z hxy hyz
    have hzx : z - x ≠ 0 := by linarith
    have e1 : f y - ((z - y) / (z - x) * f x + (y - x) / (z - x) * f z)
        = -a * ((y - x) * (z - y)) := by
      rw [hf, hf, hf]; field_simp; ring
    have e2 : f ((x + z) / 2) - (f x + f z) / 2 = -a * ((z - x) ^ 2 / 4) := by
      rw [hf, hf, hf]; ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith [sq_nonneg (x + z - 2 * y)]

#print axioms tst2021_p3
