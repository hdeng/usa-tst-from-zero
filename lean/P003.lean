import Mathlib

open Real

/-- If `cos x` is `0`, `±1/2` or `±1`, then `x` is a multiple of `π / 6`. -/
lemma sixth (x : ℝ) (h : cos x ∈ ({-1, -1 / 2, 0, 1 / 2, 1} : Set ℝ)) : ∃ a : ℤ, 6 * x = a * π := by
  have key : sin (6 * x) = 0 := by
    have h6 : sin (6 * x) = 2 * sin (3 * x) * cos (3 * x) := by
      rw [← sin_two_mul]; ring_nf
    have hs := sin_sq_add_cos_sq x
    rw [h6, sin_three_mul, cos_three_mul]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h | h | h <;> rw [h] at hs ⊢
    · have : sin x = 0 := by
        have : sin x ^ 2 = 0 := by linarith
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      rw [this]; ring
    · linear_combination (8 * sin x) * (4 * (-1 / 2) ^ 3 - 3 * (-1 / 2)) * (-1) * hs
    · ring
    · linear_combination (8 * sin x) * (4 * (1 / 2) ^ 3 - 3 * (1 / 2)) * (-1) * hs
    · have : sin x = 0 := by
        have : sin x ^ 2 = 0 := by linarith
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      rw [this]; ring
  obtain ⟨a, ha⟩ := sin_eq_zero_iff.1 key
  exact ⟨a, ha.symm⟩

/-- USA TST 2007 Problem 3. Let `0 < θ < π/2` with `cos θ` irrational. If `cos (kθ)` and
`cos ((k+1)θ)` are both rational for some positive integer `k`, then `θ = π/6`. -/
theorem tst2007_p3 (θ : ℝ) (h0 : 0 < θ) (h1 : θ < π / 2) (hirr : Irrational (cos θ))
    (k : ℕ) (hk : 0 < k) (hp : ∃ p : ℚ, cos (k * θ) = p) (hq : ∃ q : ℚ, cos ((k + 1) * θ) = q) :
    θ = π / 6 := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  -- steps 1 and 2: sum and product of `cos θ` and `cos ((2k+1)θ)`
  have hsum : cos ((2 * k + 1) * θ) + cos θ = 2 * p * q := by
    have e1 := cos_add (k * θ) ((k + 1) * θ)
    have e2 := cos_sub ((k + 1) * θ) (k * θ)
    rw [show k * θ + (k + 1) * θ = (2 * k + 1) * θ by ring] at e1
    rw [show (k + 1) * θ - k * θ = θ by ring] at e2
    rw [e1, hp, hq]; rw [e2, hp, hq]; ring
  have hprod : cos ((2 * k + 1) * θ) * cos θ = p ^ 2 + q ^ 2 - 1 := by
    have e1 := cos_add (k * θ) ((k + 1) * θ)
    have e2 := cos_sub ((k + 1) * θ) (k * θ)
    rw [show k * θ + (k + 1) * θ = (2 * k + 1) * θ by ring] at e1
    rw [show (k + 1) * θ - k * θ = θ by ring] at e2
    have s1 := sin_sq_add_cos_sq (k * θ)
    have s2 := sin_sq_add_cos_sq ((k + 1) * θ)
    rw [e1, e2]
    rw [hp] at s1 ⊢
    rw [hq] at s2 ⊢
    linear_combination (-(1 - (q : ℝ) ^ 2)) * s1 - sin (k * θ) ^ 2 * s2
  -- step 3
  set u : ℚ := p * q with hu
  set w : ℚ := u ^ 2 - (p ^ 2 + q ^ 2 - 1) with hw
  set e : ℝ := cos θ - u with he
  have hc : cos θ = u + e := by rw [he]; ring
  have hd : cos ((2 * k + 1) * θ) = u - e := by
    rw [he, hu]; push_cast; linarith
  have hee : e ^ 2 = w := by
    rw [hd, hc] at hprod
    rw [hw]; push_cast; linarith
  have heirr : ∀ B C : ℚ, (B : ℝ) * e = C → B = 0 := by
    intro B C h
    by_contra hB
    have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB
    apply hirr
    refine ⟨u + C / B, ?_⟩
    rw [hc]; push_cast; rw [← h]; field_simp
  -- step 4: the conjugate of `cos (jθ)` is `cos (j(2k+1)θ)`
  have hconj : ∀ j : ℕ, ∃ A B : ℚ, cos (j * θ) = A + B * e ∧
      cos (j * ((2 * k + 1) * θ)) = A - B * e := by
    have hrec : ∀ (j : ℕ) (t : ℝ), cos ((j + 2 : ℕ) * t)
        = 2 * cos t * cos ((j + 1 : ℕ) * t) - cos (j * t) := by
      intro j t
      have e1 := cos_add ((j + 1 : ℕ) * t) t
      have e2 := cos_sub ((j + 1 : ℕ) * t) t
      rw [show ((j + 1 : ℕ) : ℝ) * t + t = (j + 2 : ℕ) * t by push_cast; ring] at e1
      rw [show ((j + 1 : ℕ) : ℝ) * t - t = j * t by push_cast; ring] at e2
      rw [e1, e2]; ring
    have both : ∀ j : ℕ, (∃ A B : ℚ, cos (j * θ) = A + B * e ∧
        cos (j * ((2 * k + 1) * θ)) = A - B * e) ∧ (∃ A B : ℚ, cos ((j + 1 : ℕ) * θ) = A + B * e ∧
        cos ((j + 1 : ℕ) * ((2 * k + 1) * θ)) = A - B * e) := by
      intro j
      induction j with
      | zero =>
        refine ⟨⟨1, 0, by simp, by simp⟩, ⟨u, 1, ?_, ?_⟩⟩
        · simp only [zero_add, Nat.cast_one, one_mul, Rat.cast_one]; exact hc
        · simp only [zero_add, Nat.cast_one, one_mul, Rat.cast_one]; exact hd
      | succ j ih =>
        obtain ⟨⟨A, B, a1, a2⟩, ⟨A', B', b1, b2⟩⟩ := ih
        refine ⟨⟨A', B', b1, b2⟩, ⟨2 * (u * A' + B' * w) - A, 2 * (u * B' + A') - B, ?_, ?_⟩⟩
        · rw [hrec, a1, b1, hc]; push_cast; rw [← hee]; ring
        · rw [hrec, a2, b2, hd]; push_cast; rw [← hee]; ring
    exact fun j => (both j).1
  obtain ⟨A, B, a1, a2⟩ := hconj k
  have hB : B = 0 := heirr B (p - A) (by push_cast; linarith)
  rw [hB] at a1 a2
  have hsame : cos (k * θ) = cos (k * ((2 * k + 1) * θ)) := by rw [a1, a2]; simp
  -- step 5: `θ` is a rational multiple of `π`
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hrat : ∃ r : ℚ, θ = r * π := by
    obtain ⟨n, hn | hn⟩ := cos_eq_cos_iff.1 hsame
    · refine ⟨n / k ^ 2, ?_⟩
      push_cast; field_simp
      linarith
    · refine ⟨n / (k * (k + 1)), ?_⟩
      push_cast; field_simp
      linarith
  obtain ⟨r, hr⟩ := hrat
  -- steps 6 and 7: Niven's theorem
  obtain ⟨a, ha⟩ := sixth _ (niven (θ := k * θ) ⟨k * r, by rw [hr]; push_cast; ring⟩ ⟨p, hp⟩)
  obtain ⟨b, hb⟩ := sixth _ (niven (θ := (k + 1) * θ)
    ⟨(k + 1) * r, by rw [hr]; push_cast; ring⟩ ⟨q, hq⟩)
  have h6 : 6 * θ = (b - a : ℤ) * π := by push_cast; linarith
  have hlo : (0 : ℤ) < b - a := by
    have : (0 : ℝ) < (b - a : ℤ) * π := by rw [← h6]; linarith
    exact_mod_cast (pos_iff_pos_of_mul_pos this).2 pi_pos
  have hhi : b - a < (3 : ℤ) := by
    have : ((b - a : ℤ) : ℝ) * π < 3 * π := by rw [← h6]; linarith
    exact_mod_cast lt_of_mul_lt_mul_right this pi_pos.le
  -- step 8
  rcases (by omega : b - a = 1 ∨ b - a = 2) with h | h
  · rw [h] at h6; push_cast at h6; linarith
  · rw [h] at h6; push_cast at h6
    exfalso
    apply hirr
    refine ⟨1 / 2, ?_⟩
    rw [show θ = π / 3 by linarith, cos_pi_div_three]; norm_num

#print axioms tst2007_p3
