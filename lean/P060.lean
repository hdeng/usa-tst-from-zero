import Mathlib

open Finset

/-- Two different colors force a zero: `u` is not a square, `v` is. -/
lemma color_zero {F : Type*} [Field F] {u v x y : F} (hu : ¬ IsSquare u) (hv : IsSquare v)
    (h : u * x ^ 2 = v * y ^ 2) : u * x ^ 2 = 0 := by
  by_contra hne
  have hx : x ≠ 0 := by rintro rfl; simp at hne
  obtain ⟨w, rfl⟩ := hv
  apply hu
  refine ⟨w * y / x, ?_⟩
  field_simp
  linear_combination h

/-- All blocks of length at most `p` have a sum of the form (length) times (square). -/
def Good (p : ℕ) (b : ℕ → ℤ) : Prop :=
  ∀ n k : ℕ, 0 < k → k ≤ p → ∃ m : ℤ, ∑ i ∈ range k, b (n + i) = k * m ^ 2

/-- A zero modulo `p` spreads by a fixed step `m` with `0 < m < p`. -/
lemma step (p : ℕ) [Fact p.Prime] :
    ∃ m : ℕ, 0 < m ∧ m < p ∧ ∀ b : ℕ → ℤ, Good p b → ∀ n, (b n : ZMod p) = 0 →
      (b (n + m) : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  -- block sums in `ZMod p`
  have hS : ∀ b : ℕ → ℤ, Good p b → ∀ n k : ℕ, 0 < k → k ≤ p →
      ∃ m : ZMod p, ∑ i ∈ range k, (b (n + i) : ZMod p) = k * m ^ 2 := by
    intro b hb n k h1 h2
    obtain ⟨m, hm⟩ := hb n k h1 h2
    refine ⟨m, ?_⟩
    have := congrArg (fun t : ℤ => (t : ZMod p)) hm
    push_cast at this
    exact this
  rcases hp.eq_two_or_odd with h2 | hodd
  · refine ⟨1, one_pos, by omega, fun b hb n hn => ?_⟩
    obtain ⟨m, hm⟩ := hS b hb n 2 (by norm_num) (by omega)
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by rw [ZMod.natCast_eq_zero_iff, h2]
    rw [h20, zero_mul, sum_range_succ, sum_range_one, add_zero, hn, zero_add] at hm
    exact hm
  · have hex : ∃ q : ℕ, ¬ IsSquare (q : ZMod p) := by
      obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p)
        (by rw [ZMod.ringChar_zmod_n]; omega)
      exact ⟨a.val, by rwa [ZMod.natCast_zmod_val]⟩
    classical
    -- `q` is the least nonsquare
    obtain ⟨q, hq, hmin⟩ : ∃ q : ℕ, ¬ IsSquare (q : ZMod p) ∧ ∀ l < q, IsSquare (l : ZMod p) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun l hl => not_not.1 (Nat.find_min hex hl)⟩
    have hqp : q < p := by
      by_contra hle
      have h1 : q % p < q := lt_of_lt_of_le (Nat.mod_lt _ hp.pos) (not_lt.1 hle)
      have := hmin _ h1
      rw [ZMod.natCast_mod] at this
      exact hq this
    have hq2 : 2 ≤ q := by
      by_contra hlt
      have : q = 0 ∨ q = 1 := by omega
      rcases this with h | h <;> subst h <;> simp at hq
    -- the block of length `q` that starts at a zero has sum zero
    have hblock : ∀ b : ℕ → ℤ, Good p b → ∀ n, (b n : ZMod p) = 0 →
        ∑ i ∈ range q, (b (n + i) : ZMod p) = 0 := by
      intro b hb n hn
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      obtain ⟨x, hx⟩ := hS b hb n (r + 1) (by omega) (by omega)
      obtain ⟨y, hy⟩ := hS b hb (n + 1) r (by omega) (by omega)
      have e : ∑ i ∈ range (r + 1), (b (n + i) : ZMod p)
          = ∑ i ∈ range r, (b (n + 1 + i) : ZMod p) := by
        rw [sum_range_succ', add_zero, hn, add_zero]
        exact sum_congr rfl (fun i _ => by rw [show n + (i + 1) = n + 1 + i by ring])
      rw [hx]
      exact color_zero hq (hmin r (by omega)) (by rw [← hx, e, hy])
    by_cases hq2' : q = 2
    · refine ⟨1, one_pos, by omega, fun b hb n hn => ?_⟩
      have := hblock b hb n hn
      rwa [hq2', sum_range_succ, sum_range_one, add_zero, hn, zero_add] at this
    · -- `q` is odd and `q + 1` is again a square
      have hsq2 : IsSquare ((2 : ℕ) : ZMod p) := hmin 2 (by omega)
      have hdouble : ∀ l < q, IsSquare ((2 * l : ℕ) : ZMod p) := by
        intro l hl
        rw [Nat.cast_mul]
        exact hsq2.mul (hmin l hl)
      have hqodd : q % 2 = 1 := by
        by_contra h
        apply hq
        have := hdouble (q / 2) (by omega)
        rwa [show 2 * (q / 2) = q by omega] at this
      have hq1 : IsSquare ((q + 1 : ℕ) : ZMod p) := by
        have := hdouble ((q + 1) / 2) (by omega)
        rwa [show 2 * ((q + 1) / 2) = q + 1 by omega] at this
      refine ⟨q, by omega, hqp, fun b hb n hn => ?_⟩
      have h1 := hblock b hb n hn
      obtain ⟨x, hx⟩ := hS b hb n (q + 1) (by omega) (by omega)
      obtain ⟨y, hy⟩ := hS b hb (n + 1) q (by omega) (by omega)
      have e : ∑ i ∈ range (q + 1), (b (n + i) : ZMod p)
          = ∑ i ∈ range q, (b (n + 1 + i) : ZMod p) := by
        rw [sum_range_succ', add_zero, hn, add_zero]
        exact sum_congr rfl (fun i _ => by rw [show n + (i + 1) = n + 1 + i by ring])
      have h2 : ∑ i ∈ range (q + 1), (b (n + i) : ZMod p) = 0 := by
        rw [e, hy]
        exact color_zero hq hq1 (by rw [← hy, ← e, hx])
      rwa [sum_range_succ, h1, zero_add] at h2

/-- One multiple of `p` makes every term a multiple of `p`. -/
lemma spread (p : ℕ) (hp : p.Prime) (b : ℕ → ℤ) (hb : Good p b) (n : ℕ) (hn : (p : ℤ) ∣ b n) :
    ∀ t, (p : ℤ) ∣ b t := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm0, hmp, hstep⟩ := step p
  have hper : ∀ i, (b (i + p) : ZMod p) = b i := by
    intro i
    obtain ⟨x, hx⟩ := hb i p hp.pos le_rfl
    obtain ⟨y, hy⟩ := hb (i + 1) p hp.pos le_rfl
    have e : b (i + p) - b i = p * (y ^ 2 - x ^ 2) := by
      have h1 := sum_range_succ (fun j => b (i + j)) p
      have h2 := sum_range_succ' (fun j => b (i + j)) p
      have h3 : ∑ j ∈ range p, b (i + (j + 1)) = ∑ j ∈ range p, b (i + 1 + j) :=
        sum_congr rfl (fun j _ => by rw [show i + (j + 1) = i + 1 + j by ring])
      rw [h3, add_zero, hy] at h2
      rw [hx] at h1
      linarith
    have := congrArg (fun t : ℤ => (t : ZMod p)) e
    push_cast at this
    rw [ZMod.natCast_self, zero_mul] at this
    exact sub_eq_zero.1 this
  have hper' : ∀ j i, (b (i + j * p) : ZMod p) = b i := by
    intro j
    induction j with
    | zero => intro i; simp
    | succ j ih => intro i; rw [show i + (j + 1) * p = (i + j * p) + p by ring, hper, ih]
  have hmodp : ∀ i j, i % p = j % p → (b i : ZMod p) = b j := by
    intro i j hij
    rw [← Nat.mod_add_div' i p, ← Nat.mod_add_div' j p, hper', hper', hij]
  have hit : ∀ j, (b (n + j * m) : ZMod p) = 0 := by
    intro j
    induction j with
    | zero => simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (b n) p).2 hn
    | succ j ih =>
      rw [show n + (j + 1) * m = (n + j * m) + m by ring]
      exact hstep b hb _ ih
  intro t
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hm : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd hm0 h) (by omega)
  have key := hit (((t : ZMod p) - n) / m).val
  rw [← key]
  apply hmodp
  rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  field_simp
  ring

/-- All terms are divisible by the same even powers of `p`. -/
lemma pow_spread (p : ℕ) (hp : p.Prime) (e : ℕ) : ∀ b : ℕ → ℤ, Good p b → ∀ n t : ℕ,
    ((p : ℤ) ^ e) ^ 2 ∣ b n → ((p : ℤ) ^ e) ^ 2 ∣ b t := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp0 : (p : ℤ) ≠ 0 := hpZ.ne_zero
  induction e with
  | zero => intro b _ n t _; simp
  | succ e ih =>
    intro b hb n t hn
    have h1 : ∀ i, (p : ℤ) ∣ b i := by
      apply spread p hp b hb n
      refine dvd_trans ?_ hn
      exact ⟨(p : ℤ) ^ (2 * e + 1), by ring⟩
    have h2 : ∀ i, (p : ℤ) ^ 2 ∣ b i := by
      intro i
      obtain ⟨m, hm⟩ := hb i 1 one_pos hp.one_lt.le
      simp only [range_one, sum_singleton, add_zero, Nat.cast_one, one_mul] at hm
      have h3 := h1 i
      rw [hm] at h3 ⊢
      exact pow_dvd_pow_of_dvd (hpZ.dvd_of_dvd_pow h3) 2
    choose c hc using h2
    have hcgood : Good p c := by
      intro i k hk0 hkp
      obtain ⟨m, hm⟩ := hb i k hk0 hkp
      have h4 : (p : ℤ) ^ 2 * ∑ j ∈ range k, c (i + j) = k * m ^ 2 := by
        rw [← hm, mul_sum]
        exact sum_congr rfl (fun j _ => (hc _).symm)
      have h5 : (p : ℤ) ∣ m := by
        by_contra hnd
        have hcop : IsCoprime ((p : ℤ) ^ 2) (m ^ 2) :=
          ((Prime.coprime_iff_not_dvd hpZ).2 hnd).pow
        have h6 : (p : ℤ) ^ 2 ∣ k := hcop.dvd_of_dvd_mul_right ⟨_, h4.symm⟩
        have h7 : p ^ 2 ∣ k := by exact_mod_cast h6
        have h8 := Nat.le_of_dvd hk0 h7
        have h9 := hp.two_le
        nlinarith
      obtain ⟨m', rfl⟩ := h5
      refine ⟨m', mul_left_cancel₀ (pow_ne_zero 2 hp0) ?_⟩
      rw [h4]; ring
    have h6 := ih c hcgood n t
    have e1 : ((p : ℤ) ^ (e + 1)) ^ 2 = (p : ℤ) ^ 2 * ((p : ℤ) ^ e) ^ 2 := by ring
    rw [e1, hc n] at hn
    rw [e1, hc t]
    exact mul_dvd_mul_left _ (h6 ((mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)).1 hn))

/-- USA TST 2014 Problem 2. Let `a 1, a 2, ...` be integers such that for all positive integers
`n, k` the average `(a n + ... + a (n + k - 1)) / k` (computed in the rationals) is the square of an
integer. Then all terms are equal to one and the same perfect square. -/
theorem tst2014_p2 (a : ℕ → ℤ)
    (h : ∀ n k : ℕ, 0 < n → 0 < k →
      ∃ m : ℤ, (∑ i ∈ Finset.range k, (a (n + i) : ℚ)) / k = (m : ℚ) ^ 2) :
    ∃ m : ℤ, ∀ n : ℕ, 0 < n → a n = m ^ 2 := by
  have hgood : ∀ p, Good p (fun i => a (i + 1)) := by
    intro p n k hk _
    obtain ⟨m, hm⟩ := h (n + 1) k (by omega) hk
    have hk' : (k : ℚ) ≠ 0 := by positivity
    rw [div_eq_iff hk'] at hm
    refine ⟨m, ?_⟩
    have e : ∑ i ∈ range k, a (n + i + 1) = ∑ i ∈ range k, a (n + 1 + i) :=
      sum_congr rfl (fun i _ => by rw [show n + i + 1 = n + 1 + i by ring])
    simp only [e]
    have : ((∑ i ∈ range k, a (n + 1 + i) : ℤ) : ℚ) = ((k * m ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hm]; ring
    exact_mod_cast this
  have hsq : ∀ i, ∃ s : ℕ, a (i + 1) = (s : ℤ) ^ 2 := by
    intro i
    obtain ⟨m, hm⟩ := hgood 1 i 1 one_pos le_rfl
    simp only [range_one, sum_singleton, add_zero, Nat.cast_one, one_mul] at hm
    exact ⟨m.natAbs, by rw [hm, Int.natCast_natAbs, sq_abs]⟩
  choose s hs using hsq
  have hdvd : ∀ i j, s i ∣ s j := by
    intro i j
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hpe
    have h1 : ((p : ℤ) ^ e) ^ 2 ∣ a (i + 1) := by
      rw [hs i]; exact pow_dvd_pow_of_dvd (by exact_mod_cast hpe) 2
    have h2 := pow_spread p hp e _ (hgood p) i j h1
    simp only [hs j] at h2
    have h3 : (p ^ e) ^ 2 ∣ s j ^ 2 := by exact_mod_cast h2
    exact (Nat.pow_dvd_pow_iff two_ne_zero).1 h3
  refine ⟨s 0, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  rw [hs i, Nat.dvd_antisymm (hdvd i 0) (hdvd 0 i)]

#print axioms tst2014_p2
