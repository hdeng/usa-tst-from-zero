import Mathlib

open Finset fwdDiff

/-- `x ↦ x` summed over blocks: a range of length `a * b` splits into `b` blocks of length `a`. -/
lemma sum_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ x ∈ range (a * b), f x = ∑ z ∈ range b, ∑ y ∈ range a, f (a * z + y) := by
  induction b with
  | zero => simp
  | succ b ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

/-- Steps 6 to 8: `∑_{x < p^e} x^(p-1) ≡ -p^(e-1) (mod p^e)` for an odd prime `p`. -/
lemma block_sum (p : ℕ) (hp : p.Prime) (hodd : Odd p) (e : ℕ) :
    ((p : ℤ) ^ (e + 1)) ∣ (∑ x ∈ range (p ^ (e + 1)), (x : ℤ) ^ (p - 1)) + (p : ℤ) ^ e := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  induction e with
  | zero =>
    rw [zero_add, pow_one, pow_one, pow_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have h1 : ∀ x ∈ range q, ((x + 1 : ℕ) : ZMod p) ^ (p - 1) = 1 := by
      intro x hx
      apply ZMod.pow_card_sub_one_eq_one
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      have := Nat.le_of_dvd (by omega) h
      have := mem_range.1 hx
      omega
    have h2 : ∑ x ∈ range p, (x : ZMod p) ^ (p - 1) = q := by
      calc ∑ x ∈ range p, (x : ZMod p) ^ (p - 1) = ∑ x ∈ range (q + 1), (x : ZMod p) ^ (p - 1) := by
            rw [← hq]
        _ = q := by
            rw [sum_range_succ', sum_congr rfl h1, Nat.cast_zero, zero_pow (by omega)]; simp
    rw [h2]
    have h3 : ((q + 1 : ℕ) : ZMod p) = 0 := by rw [← hq]; exact ZMod.natCast_self p
    exact_mod_cast h3
  | succ e ih =>
    -- one column
    have hcol : ∀ y : ℕ, ((p : ℤ) ^ (e + 2)) ∣
        (∑ z ∈ range p, ((p ^ (e + 1) * z + y : ℕ) : ℤ) ^ (p - 1)) - p * (y : ℤ) ^ (p - 1) := by
      intro y
      have h1 : ∀ z : ℕ, ((p : ℤ) ^ (e + 2)) ∣ ((p ^ (e + 1) * z + y : ℕ) : ℤ) ^ (p - 1)
          - ((y : ℤ) ^ (p - 1) + (p - 1 : ℕ) * (y : ℤ) ^ (p - 1 - 1) * (p ^ (e + 1) * z)) := by
        intro z
        obtain ⟨k, hk⟩ :=
          Polynomial.binomExpansion (Polynomial.X ^ (p - 1) : Polynomial ℤ) (y : ℤ) (p ^ (e + 1) * z)
        simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
          Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_C] at hk
        have h2 : ((p ^ (e + 1) * z + y : ℕ) : ℤ) = y + p ^ (e + 1) * z := by push_cast; ring
        rw [h2, hk]
        refine ⟨p ^ e * z ^ 2 * k, ?_⟩
        rw [show e + 2 = e + 1 + 1 from rfl, pow_succ, pow_succ]; push_cast; ring
      have h2 := dvd_sum (s := range p) fun z _ => h1 z
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range,
        nsmul_eq_mul] at h2
      obtain ⟨w, hw⟩ := hodd
      have h3 : (∑ z ∈ range p, (z : ℤ)) = p * w := by
        have h4 := sum_range_id_mul_two p
        have h5 : (∑ z ∈ range p, z) = p * w := by
          rw [show p - 1 = w * 2 by omega, ← mul_assoc] at h4
          exact Nat.eq_of_mul_eq_mul_right (by norm_num) h4
        rw [← Nat.cast_sum, h5, Nat.cast_mul]
      rw [h3] at h2
      have h6 : (p : ℤ) ^ (e + 2) ∣ (p - 1 : ℕ) * (y : ℤ) ^ (p - 1 - 1) * (p ^ (e + 1) * (p * w)) :=
        ⟨(p - 1 : ℕ) * (y : ℤ) ^ (p - 1 - 1) * w, by rw [show e + 2 = e + 1 + 1 from rfl, pow_succ]; ring⟩
      have := dvd_add h2 h6
      convert this using 1; ring
    have h1 := dvd_sum (s := range (p ^ (e + 1))) fun y _ => hcol y
    rw [sum_sub_distrib, ← mul_sum] at h1
    have h2 : ∑ x ∈ range (p ^ (e + 1 + 1)), (x : ℤ) ^ (p - 1)
        = ∑ y ∈ range (p ^ (e + 1)), ∑ z ∈ range p, ((p ^ (e + 1) * z + y : ℕ) : ℤ) ^ (p - 1) := by
      rw [pow_succ, sum_blocks (fun x : ℕ => (x : ℤ) ^ (p - 1)), sum_comm]
    rw [← h2] at h1
    have h3 : (p : ℤ) ^ (e + 2) ∣ p * ((∑ x ∈ range (p ^ (e + 1)), (x : ℤ) ^ (p - 1)) + (p : ℤ) ^ e) := by
      rw [show e + 2 = e + 1 + 1 from rfl, pow_succ']; exact mul_dvd_mul_left _ ih
    have := dvd_add h1 h3
    convert this using 1; rw [pow_succ]; ring

/-- Step 5: the sum of `x^(p-1)` over `x < n` is not divisible by `n` if the odd prime `p` divides `n`. -/
lemma full_sum (p n : ℕ) (hp : p.Prime) (hodd : Odd p) (hn : n ≠ 0) (hpn : p ∣ n) :
    ¬ (n : ℤ) ∣ (p - 1).factorial * ∑ x ∈ range n, (x : ℤ) ^ (p - 1) := by
  intro h
  obtain ⟨e, r, hr, hnr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  rcases e with _ | e
  · rw [pow_zero, one_mul] at hnr; exact hr (hnr ▸ hpn)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have h1 : (p : ℤ) ^ (e + 1) ∣ (p - 1).factorial * ∑ x ∈ range n, (x : ℤ) ^ (p - 1) := by
    refine Dvd.dvd.trans ?_ h
    rw [hnr]; push_cast; exact dvd_mul_right _ _
  have hf : ¬ (p : ℤ) ∣ ((p - 1).factorial : ℤ) := by
    rw [Int.natCast_dvd_natCast, hp.dvd_factorial]
    have := hp.pos; omega
  have h2 := (hpZ.pow_dvd_of_dvd_mul_left _ hf h1)
  -- all blocks have the same sum
  have h3 : (p : ℤ) ^ (e + 1) ∣ ∑ x ∈ range n, (x : ℤ) ^ (p - 1)
      - r * ∑ x ∈ range (p ^ (e + 1)), (x : ℤ) ^ (p - 1) := by
    rw [hnr, sum_blocks (fun x : ℕ => (x : ℤ) ^ (p - 1))]
    have : (r : ℤ) * ∑ x ∈ range (p ^ (e + 1)), (x : ℤ) ^ (p - 1)
        = ∑ z ∈ range r, ∑ x ∈ range (p ^ (e + 1)), (x : ℤ) ^ (p - 1) := by simp
    rw [this, ← sum_sub_distrib]
    apply dvd_sum
    intro z _
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro y _
    refine Dvd.dvd.trans ?_ (sub_dvd_pow_sub_pow _ _ _)
    exact ⟨z, by push_cast; ring⟩
  have h4 := (dvd_sub_right h2).1 h3
  have hrZ : ¬ (p : ℤ) ∣ (r : ℤ) := by rwa [Int.natCast_dvd_natCast]
  have h5 := hpZ.pow_dvd_of_dvd_mul_left _ hrZ h4
  have h6 := (dvd_add_right h5).1 (block_sum p hp hodd e)
  have h7 : p ^ (e + 1) ∣ p ^ e := by exact_mod_cast h6
  have := Nat.le_of_dvd (pow_pos hp.pos _) h7
  have := Nat.pow_lt_pow_right hp.one_lt (show e < e + 1 by omega)
  omega

/-- Step 4: if all rows `g(x) + j x`, `j ≤ k`, are bijections then `k! ∑ x^k = 0`. -/
lemma eliminate (n : ℕ) [NeZero n] (k : ℕ) (g : ZMod n → ZMod n)
    (h : ∀ j ≤ k, Function.Bijective fun x => g x + (j : ZMod n) * x) :
    (k.factorial : ZMod n) * ∑ x : ZMod n, x ^ k = 0 ∨ k = 0 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact Or.inr hk
  left
  have h1 : ∀ x : ZMod n, ∑ j ∈ range (k + 1), ((-1) ^ (k - j) * (k.choose j : ℤ)) • (g x + (j : ZMod n) * x) ^ k
      = (k.factorial : ZMod n) * x ^ k := by
    intro x
    let P : Polynomial (ZMod n) := (Polynomial.C (g x) + Polynomial.X * Polynomial.C x) ^ k
    have h2 := fwdDiff_iter_eq_sum_shift (1 : ZMod n) (fun t : ZMod n => (g x + t * x) ^ k) k 0
    simp only [nsmul_eq_mul, mul_one, zero_add] at h2
    rw [← h2]
    have h3 : (fun t : ZMod n => (g x + t * x) ^ k)
        = (∑ i ∈ range k, ((g x) ^ (k - i) * x ^ i * (k.choose i : ZMod n)) • fun t : ZMod n => t ^ i)
          + x ^ k • fun t : ZMod n => t ^ k := by
      funext t
      rw [add_comm (g x), add_pow, sum_range_succ]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      · apply sum_congr rfl; intro i _; rw [mul_pow]; ring
      · simp [mul_pow]; ring
    rw [h3, fwdDiff_iter_add, fwdDiff_iter_finsetSum, fwdDiff_iter_const_smul, fwdDiff_iter_eq_factorial]
    rw [sum_congr rfl (fun i hi => by
      rw [fwdDiff_iter_const_smul, fwdDiff_iter_pow_eq_zero_of_lt (mem_range.1 hi), smul_zero])]
    simp [mul_comm]
  rw [mul_sum, sum_congr rfl (fun x _ => (h1 x).symm), sum_comm]
  have h4 : ∀ j ∈ range (k + 1), ∑ x : ZMod n, ((-1) ^ (k - j) * (k.choose j : ℤ)) • (g x + (j : ZMod n) * x) ^ k
      = ((-1) ^ (k - j) * (k.choose j : ℤ)) • ∑ x : ZMod n, x ^ k := by
    intro j hj
    rw [← smul_sum]
    congr 1
    exact (h j (by have := mem_range.1 hj; omega)).sum_comp (fun x => x ^ k)
  rw [sum_congr rfl h4, ← sum_smul]
  have h5 : ∑ j ∈ range (k + 1), ((-1) ^ (k - j) * (k.choose j : ℤ)) = 0 := by
    have := add_pow (1 : ℤ) (-1) k
    rw [add_neg_cancel, zero_pow hk.ne'] at this
    rw [this]; apply sum_congr rfl; intro j _; simp
  rw [h5, zero_smul]

/-- Sums over `ZMod n` and sums over `0, ..., n - 1`. -/
lemma sum_zmod (n : ℕ) [NeZero n] (k : ℕ) :
    ∑ x : ZMod n, x ^ k = ((∑ x ∈ range n, (x : ℤ) ^ k : ℤ) : ZMod n) := by
  push_cast
  symm
  apply sum_bij (fun (x : ℕ) _ => (x : ZMod n))
  · intro x _; exact mem_univ _
  · intro x hx y hy hxy
    rw [ZMod.natCast_eq_natCast_iff] at hxy
    exact hxy.eq_of_lt_of_lt (mem_range.1 hx) (mem_range.1 hy)
  · intro y _; exact ⟨y.val, mem_range.2 (ZMod.val_lt y), by simp⟩
  · intro x _; rfl

/-- USA TST 2019 Problem 2. A bijection `g` of `ℤ/nℤ` such that all the 101 functions
`g(x), g(x) + x, ..., g(x) + 100 x` are bijections exists, for a positive integer `n`, exactly when
every prime factor of `n` is larger than `101` (in particular for `n = 1`). -/
theorem tst2019_p2 (n : ℕ) (hn : 0 < n) :
    (∃ g : ZMod n → ZMod n, Function.Bijective g ∧
      ∀ j : ℕ, j ≤ 100 → Function.Bijective fun x => g x + (j : ZMod n) * x) ↔
      ∀ p : ℕ, p.Prime → p ∣ n → 101 < p := by
  haveI : NeZero n := ⟨hn.ne'⟩
  constructor
  · rintro ⟨g, -, hg⟩ p hp hpn
    by_contra hle
    push Not at hle
    have h1 := (eliminate n (p - 1) g (fun j hj => hg j (by omega))).resolve_right
      (by have := hp.two_le; omega)
    rw [sum_zmod] at h1
    have h2 : (n : ℤ) ∣ (p - 1).factorial * ∑ x ∈ range n, (x : ℤ) ^ (p - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at h1 ⊢; exact h1
    rcases hp.eq_two_or_odd' with rfl | hodd
    · -- step 3
      simp only [Nat.add_one_sub_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one,
        show 2 - 1 = 1 from rfl] at h2
      have h3 : n ∣ ∑ x ∈ range n, x := by
        rw [← Nat.cast_sum] at h2; exact Int.natCast_dvd_natCast.1 h2
      obtain ⟨q, hq⟩ := h3
      have h4 := sum_range_id_mul_two n
      rw [hq, mul_assoc] at h4
      have h5 := Nat.eq_of_mul_eq_mul_left hn h4
      obtain ⟨w, hw⟩ := hpn
      omega
    · exact full_sum p n hp hodd hn.ne' hpn h2
  · intro h
    have hunit : ∀ j : ℕ, 1 ≤ j → j ≤ 101 → IsUnit (j : ZMod n) := by
      intro j h1 h2
      rw [ZMod.isUnit_iff_coprime]
      apply Nat.Coprime.symm
      apply Nat.coprime_of_dvd
      intro p hp hpn hpj
      have := h p hp hpn
      have := Nat.le_of_dvd (by omega) hpj
      omega
    refine ⟨id, Function.bijective_id, fun j hj => ?_⟩
    have h1 := (hunit (j + 1) (by omega) (by omega))
    have h2 : (fun x : ZMod n => id x + (j : ZMod n) * x) = fun x => ((j + 1 : ℕ) : ZMod n) * x := by
      funext x; push_cast; simp; ring
    rw [h2]
    exact (Units.mulLeft_bijective h1.unit)

#print axioms tst2019_p2
