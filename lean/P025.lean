import Mathlib

open Polynomial

/-- `g` is the greatest common divisor of the infinite list `u 0, u 1, u 2, ...`. -/
def IsGCD (u : ℕ → ℤ) (g : ℕ) : Prop :=
  (∀ k, (g : ℤ) ∣ u k) ∧ ∀ d : ℕ, (∀ k, (d : ℤ) ∣ u k) → d ∣ g

/-- USA TST 2010 Problem 1. Let `P` be a polynomial with integer coefficients, `P(0) = 0` and
`gcd (P(0), P(1), P(2), ...) = 1`. Then there are infinitely many positive integers `n` with
`gcd (P(n) - P(0), P(n+1) - P(1), P(n+2) - P(2), ...) = n`. -/
theorem tst2010_p1 (P : ℤ[X]) (h0 : P.eval 0 = 0) (h1 : IsGCD (fun k => P.eval (k : ℤ)) 1) :
    {n : ℕ | 0 < n ∧
      IsGCD (fun k => P.eval ((n + k : ℕ) : ℤ) - P.eval (k : ℤ)) n}.Infinite := by
  -- step 2: the derivative is nonzero at some natural number `m`
  have hder : derivative P ≠ 0 := by
    intro hd
    have h2 := natDegree_eq_zero_of_derivative_eq_zero hd
    rw [natDegree_eq_zero] at h2
    obtain ⟨c, rfl⟩ := h2
    simp only [eval_C] at h0
    subst h0
    have := h1.2 2 (fun k => by simp)
    norm_num at this
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (derivative P).eval (m : ℤ) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hder
    apply eq_zero_of_infinite_isRoot
    exact (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono
      (by rintro _ ⟨k, rfl⟩; exact hall k)
  set s := (derivative P).eval (m : ℤ) with hs
  have hdiff : ∀ n k : ℕ, (n : ℤ) ∣ P.eval ((n + k : ℕ) : ℤ) - P.eval (k : ℤ) := by
    intro n k
    have := sub_dvd_eval_sub ((n + k : ℕ) : ℤ) (k : ℤ) P
    rwa [show ((n + k : ℕ) : ℤ) - (k : ℤ) = n by push_cast; ring] at this
  -- step 3: all primes that do not divide `s` work
  have hinf : ({n : ℕ | n.Prime} \ {n : ℕ | n ∣ s.natAbs}).Infinite := by
    apply Nat.infinite_setOfPred_prime.diff
    apply (Finset.finite_toSet s.natAbs.divisors).subset
    intro n hn
    simp only [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨hn, Int.natAbs_ne_zero.2 hm⟩
  refine hinf.mono ?_
  rintro n ⟨hn, hns⟩
  replace hn : n.Prime := hn
  have hns' : ¬ (n : ℤ) ∣ s := fun h => hns (Int.natCast_dvd.1 h)
  -- step 5
  obtain ⟨c, hc⟩ := binom_expansion P (m : ℤ) (n : ℤ)
  have hsqn : ¬ ((n : ℤ) ^ 2) ∣ P.eval ((n + m : ℕ) : ℤ) - P.eval (m : ℤ) := by
    intro h
    rw [show ((n + m : ℕ) : ℤ) = m + n by push_cast; ring, hc, ← hs] at h
    have h2 : (n : ℤ) ^ 2 ∣ s * n := by
      have := dvd_sub h (dvd_mul_left ((n : ℤ) ^ 2) c)
      rwa [show P.eval (m : ℤ) + s * n + c * n ^ 2 - P.eval (m : ℤ) - c * n ^ 2 = s * n by ring]
        at this
    rw [sq] at h2
    exact hns' ((mul_dvd_mul_iff_right (by exact_mod_cast hn.ne_zero)).1 h2)
  refine ⟨hn.pos, hdiff n, fun d hd => ?_⟩
  have hd0 : d ≠ 0 := by
    rintro rfl
    apply hsqn
    have := hd m
    simp only [Nat.cast_zero, zero_dvd_iff] at this
    rw [this]; exact dvd_zero _
  -- step 4: no other prime divides `d`
  have honly : ∀ {q : ℕ}, q.Prime → q ∣ d → q = n := by
    intro q hq hqd
    by_contra hne
    have : Fact q.Prime := ⟨hq⟩
    have hn0 : (n : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hn).1 h)
    let f := P.map (Int.castRingHom (ZMod q))
    have hf : ∀ k : ℕ, ((P.eval (k : ℤ) : ℤ) : ZMod q) = f.eval (k : ZMod q) := by
      intro k
      have := eval_intCast_map (Int.castRingHom (ZMod q)) P (k : ℤ)
      simp only [Int.cast_natCast, eq_intCast] at this
      exact this.symm
    have hper : ∀ k : ℕ, f.eval ((n + k : ℕ) : ZMod q) = f.eval (k : ZMod q) := by
      intro k
      have h2 : ((q : ℕ) : ℤ) ∣ P.eval ((n + k : ℕ) : ℤ) - P.eval (k : ℤ) :=
        dvd_trans (by exact_mod_cast hqd) (hd k)
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
      rw [Int.cast_sub, hf, hf] at h2
      exact sub_eq_zero.1 h2
    have hzero : ∀ j : ℕ, f.eval ((j * n : ℕ) : ZMod q) = 0 := by
      intro j
      induction j with
      | zero => rw [zero_mul, ← hf]; simp [h0]
      | succ j ih => rw [show (j + 1) * n = n + j * n by ring, hper, ih]
    have hq1 := h1.2 q (fun k => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hf]
      have := hzero ((k : ZMod q) / n).val
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hn0] at this
      exact this)
    exact hq.one_lt.ne' (Nat.dvd_one.1 hq1)
  -- step 6
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hd0 honly
  generalize d.primeFactorsList.length = e at hpow
  subst hpow
  have he : e < 2 := by
    by_contra hge
    apply hsqn
    refine dvd_trans ?_ (hd m)
    push_cast
    exact pow_dvd_pow _ (by omega)
  calc n ^ e ∣ n ^ 1 := pow_dvd_pow _ (by omega)
    _ = n := pow_one n

#print axioms tst2010_p1
