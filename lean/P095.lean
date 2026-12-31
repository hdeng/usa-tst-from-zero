import Mathlib

/-- The staircase bound: `b n ≤ 1 + 2 + ... + n`. -/
lemma stair (b : ℕ → ℕ) (h1 : b 1 = 1)
    (hdec : ∀ n : ℕ, 0 < n → (b (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 < (b n : ℝ) / (n : ℝ) ^ 2) :
    ∀ n : ℕ, 2 * b (n + 1) ≤ (n + 1) * (n + 2) := by
  intro n
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    have h := hdec (n + 1) (by omega)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
    have h2 : b (n + 2) * (n + 1) ^ 2 < b (n + 1) * (n + 2) ^ 2 := by exact_mod_cast h
    obtain ⟨t, ht⟩ : ∃ t, (n + 2) * (n + 3) = 2 * t := by
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (n + 2)
      exact ⟨t, by rw [← two_mul] at ht; exact ht⟩
    change 2 * b (n + 2) ≤ (n + 2) * (n + 3)
    by_contra hlt
    have h3 : (n + 2) * (n + 3) + 2 ≤ 2 * b (n + 2) := by omega
    have h4 : 2 * b (n + 2) * (n + 1) ^ 2 < (n + 1) * (n + 2) * (n + 2) ^ 2 := by
      calc 2 * b (n + 2) * (n + 1) ^ 2 = 2 * (b (n + 2) * (n + 1) ^ 2) := by ring
        _ < 2 * (b (n + 1) * (n + 2) ^ 2) := by omega
        _ = (2 * b (n + 1)) * (n + 2) ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ih
    have h5 := lt_of_le_of_lt (Nat.mul_le_mul_right ((n + 1) ^ 2) h3) h4
    nlinarith

/-- The property of the problem: `r` is the largest real number with `b n / n² ≥ r` for all `n`. -/
def Largest (b : ℕ → ℕ) (r : ℝ) : Prop :=
  IsGreatest {s : ℝ | ∀ n : ℕ, 0 < n → s ≤ (b n : ℝ) / (n : ℝ) ^ 2} r

lemma largest_of (b : ℕ → ℕ) (r : ℝ) (N : ℕ)
    (hlo : ∀ n : ℕ, 0 < n → r ≤ (b n : ℝ) / (n : ℝ) ^ 2)
    (hhi : ∀ n : ℕ, N < n → (b n : ℝ) / (n : ℝ) ^ 2 ≤ r + 2 / n) : Largest b r := by
  refine ⟨hlo, fun s hs => ?_⟩
  by_contra hlt
  have hd : 0 < s - r := by linarith [not_le.1 hlt]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (s - r))
  have hk : (0 : ℝ) < (n + N + 1 : ℕ) := by positivity
  have h1 := hs (n + N + 1) (by omega)
  have h2 := hhi (n + N + 1) (by omega)
  have h3 : 2 / ((n + N + 1 : ℕ) : ℝ) < s - r := by
    rw [div_lt_iff₀ hk]
    rw [div_lt_iff₀ hd] at hn
    have : (n : ℝ) ≤ (n + N + 1 : ℕ) := by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    nlinarith
  linarith

/-- The staircase numbers. -/
lemma tri_cast (n : ℕ) : ((n * (n + 1) / 2 : ℕ) : ℝ) = n * (n + 1) / 2 := by
  rw [Nat.cast_div (Nat.even_mul_succ_self n).two_dvd (by norm_num)]
  push_cast; ring

lemma tri_div (n : ℕ) (hn : 0 < n) :
    ((n * (n + 1) / 2 : ℕ) : ℝ) / (n : ℝ) ^ 2 = 1 / 2 + 1 / (2 * n) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [tri_cast]; field_simp

/-- USA TST 2020 Problem 1. Positive integers `b 1, b 2, ...` satisfy
`1 = b 1 / 1² > b 2 / 2² > b 3 / 3² > ...`, and `r` is the largest real number with `b n / n² ≥ r`
for all positive integers `n`. The possible values of `r` are exactly the reals in `[0, 1/2]`. -/
theorem tst2020_p1 :
    {r : ℝ | ∃ b : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < b n) ∧ 1 = (b 1 : ℝ) / (1 : ℝ) ^ 2 ∧
      (∀ n : ℕ, 0 < n → (b (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 < (b n : ℝ) / (n : ℝ) ^ 2) ∧
      IsGreatest {s : ℝ | ∀ n : ℕ, 0 < n → s ≤ (b n : ℝ) / (n : ℝ) ^ 2} r}
      = Set.Icc 0 (1 / 2) := by
  ext r
  constructor
  · rintro ⟨b, -, h1, hdec, hr⟩
    have h1' : b 1 = 1 := by
      have : (b 1 : ℝ) = 1 := by rw [h1]; norm_num
      exact_mod_cast this
    refine ⟨hr.2 (fun n _ => by positivity), ?_⟩
    by_contra hlt
    have hd : 0 < r - 1 / 2 := by linarith [not_le.1 hlt]
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (r - 1 / 2))
    have h2 := hr.1 (n + 1) (by omega)
    have h3 : (2 : ℝ) * b (n + 1) ≤ (n + 1) * (n + 2) := by exact_mod_cast stair b h1' hdec n
    rw [le_div_iff₀ (by positivity)] at h2
    push_cast at h2
    rw [div_lt_iff₀ hd] at hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · rintro ⟨h0, h2⟩
    rcases h2.lt_or_eq with hlt | heq
    · -- targets below `1/2`
      let c : ℕ → ℕ := fun n => ⌈r * n ^ 2 + n⌉₊
      have hc1 : ∀ n : ℕ, r * n ^ 2 + n ≤ c n := fun n => Nat.le_ceil _
      have hc2 : ∀ n : ℕ, (c n : ℝ) < r * n ^ 2 + n + 1 := fun n =>
        Nat.ceil_lt_add_one (by positivity)
      have hcdec : ∀ n : ℕ, 0 < n →
          (c (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 < (c n : ℝ) / (n : ℝ) ^ 2 := by
        intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have e1 := hc2 (n + 1)
        have e2 := hc1 n
        calc (c (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2
            < (r * ((n + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
              gcongr
          _ < (r * n ^ 2 + n) / (n : ℝ) ^ 2 := by
              rw [div_lt_div_iff₀ (by positivity) (by positivity)]
              push_cast
              nlinarith
          _ ≤ _ := by gcongr
      obtain ⟨N, hN⟩ := exists_nat_gt (3 / (1 / 2 - r) + 2)
      have hd : 0 < 1 / 2 - r := by linarith
      have hN2R : (2 : ℝ) < N := lt_of_le_of_lt (by have : 0 < 3 / (1 / 2 - r) := by positivity
                                                    linarith) hN
      have hN2 : 2 < N := by exact_mod_cast hN2R
      have hNbig : 3 < (N : ℝ) * (1 / 2 - r) := by
        have : 3 / (1 / 2 - r) < N := by linarith
        rwa [div_lt_iff₀ hd] at this
      have hcN : (c N : ℝ) < N * (N + 1) / 2 := by
        have := hc2 N
        nlinarith
      let b : ℕ → ℕ := fun n => if n < N then n * (n + 1) / 2 else c n
      have hb1 : ∀ n, n < N → b n = n * (n + 1) / 2 := fun n h => ite_eq_left h
      have hb2 : ∀ n, ¬ n < N → b n = c n := fun n h => ite_eq_right h
      refine ⟨b, ?_, ?_, ?_, ?_⟩
      · intro n hn
        by_cases h : n < N
        · rw [hb1 n h]
          apply Nat.div_pos _ (by norm_num)
          nlinarith
        · rw [hb2 n h]
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          exact Nat.ceil_pos.2 (by positivity)
      · rw [hb1 1 (by omega)]; norm_num
      · intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        by_cases h : n < N
        · rw [hb1 n h, tri_div n hn]
          have hstep : 1 / (2 * ((n + 1 : ℕ) : ℝ)) < 1 / (2 * n) := by
            apply one_div_lt_one_div_of_lt (by positivity)
            push_cast; linarith
          by_cases h' : n + 1 < N
          · rw [hb1 _ h', tri_div _ (by omega)]
            linarith
          · obtain rfl : n + 1 = N := by omega
            rw [hb2 _ h']
            have e3 : (c (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 < 1 / 2 + 1 / (2 * ((n + 1 : ℕ) : ℝ)) := by
              rw [← tri_div (n + 1) (by omega), tri_cast]
              gcongr
            linarith
        · rw [hb2 n h, hb2 (n + 1) (by omega)]
          exact hcdec n hn
      · apply largest_of b r N
        · intro n hn
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          by_cases h : n < N
          · rw [hb1 n h, tri_div n hn]
            have : 0 < 1 / (2 * (n : ℝ)) := by positivity
            linarith
          · rw [hb2 n h, le_div_iff₀ (by positivity)]
            linarith [hc1 n]
        · intro n hn
          have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          rw [hb2 n (by omega), div_le_iff₀ (by positivity)]
          have := hc2 n
          have e : (r + 2 / n) * (n : ℝ) ^ 2 = r * n ^ 2 + 2 * n := by field_simp
          rw [e]; linarith
    · -- the target `1/2`
      subst heq
      refine ⟨fun n => n * (n + 1) / 2, ?_, by norm_num, ?_, ?_⟩
      · intro n hn
        apply Nat.div_pos _ (by norm_num)
        nlinarith
      · intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        rw [tri_div n hn, tri_div (n + 1) (by omega)]
        have : 1 / (2 * ((n + 1 : ℕ) : ℝ)) < 1 / (2 * n) := by
          apply one_div_lt_one_div_of_lt (by positivity)
          push_cast; linarith
        linarith
      · apply largest_of _ _ 0
        · intro n hn
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          rw [tri_div n hn]
          have : 0 < 1 / (2 * (n : ℝ)) := by positivity
          linarith
        · intro n hn
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          rw [tri_div n hn]
          have : 1 / (2 * (n : ℝ)) ≤ 2 / n := by
            rw [div_le_div_iff₀ (by positivity) hn0]; linarith
          linarith

#print axioms tst2020_p1
