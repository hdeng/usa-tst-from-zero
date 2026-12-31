import Mathlib

open Finset Polynomial

/-- A function that respects congruences modulo every number (such as a polynomial or its iterates). -/
def Resp (f : ℤ → ℤ) : Prop := ∀ N a b : ℤ, N ∣ a - b → N ∣ f a - f b

lemma Resp.iter {f : ℤ → ℤ} (hf : Resp f) (k : ℕ) : Resp f^[k] := by
  induction k with
  | zero => intro N a b h; exact h
  | succ k ih =>
    intro N a b h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hf N _ _ (ih N a b h)

/-- If `x_d = 0` modulo `N` then `x_(d k + t) = x_t` modulo `N`. -/
lemma period {f : ℤ → ℤ} (hf : Resp f) (N : ℤ) (d : ℕ) (h : N ∣ f^[d] 0) (k t : ℕ) :
    N ∣ f^[d * k + t] 0 - f^[t] 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : f^[d * (k + 1) + t] 0 = f^[d * k + t] (f^[d] 0) := by
      rw [← Function.iterate_add_apply]; congr 1; ring
    have h2 := hf.iter (d * k + t) N (f^[d] 0) 0 (by simpa using h)
    rw [h1]
    have := dvd_add h2 ih
    convert this using 1; ring

/-- Part 1, steps 2 to 5, for a loop of prime length `l`. -/
lemma gap (f : ℤ → ℤ) (hf : Resp f) (n l : ℕ) (hl : l.Prime) (hln : ¬ l ∣ n)
    (h1 : ¬ (n : ℤ) ∣ f 0) (h2 : (n : ℤ) ∣ f^[l] 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q < p ∧ ¬ q ∣ n := by
  classical
  have h3 : ∃ p k : ℕ, p.Prime ∧ p ^ k ∣ n ∧ ¬ (p : ℤ) ^ k ∣ f 0 := by
    by_contra hno
    push Not at hno
    apply h1
    rw [Int.natCast_dvd]
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro p k hp hk
    have := hno p k hp hk
    rw [← Int.natCast_dvd]; push_cast; exact this
  obtain ⟨p, hk⟩ := h3
  set j := Nat.find hk with hj
  obtain ⟨hp, hjn, hj0⟩ := Nat.find_spec hk
  rw [← hj] at hjn hj0
  have hjpos : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, pow_zero] at hj0; exact absurd (one_dvd _) hj0
    · exact h
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hprev : (p : ℤ) ^ i ∣ f 0 := by
    by_contra h
    have := Nat.find_min hk (m := i) (by omega)
    exact this ⟨hp, (pow_dvd_pow p (by omega)).trans hjn, h⟩
  -- all members of the loop are multiples of `p ^ i`
  have hall : ∀ t, (p : ℤ) ^ i ∣ f^[t] 0 := by
    intro t
    have := period hf _ 1 (by simpa using hprev) t 0
    simpa using this
  choose z hz using hall
  have hlj : ((p : ℤ) ^ j) ∣ f^[l] 0 := by
    refine Dvd.dvd.trans ?_ h2
    exact_mod_cast hjn
  -- step 4
  have hdist : ∀ s t, s < t → t < l → ¬ (p : ℤ) ^ j ∣ f^[t] 0 - f^[s] 0 := by
    intro s t hst htl h
    obtain ⟨d, hd⟩ : ∃ d, d = l - t + s := ⟨_, rfl⟩
    have h4 : (p : ℤ) ^ j ∣ f^[d] 0 := by
      have h5 := hf.iter (l - t) _ _ _ h
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← hd, Nat.sub_add_cancel htl.le] at h5
      have := dvd_sub hlj h5
      convert this using 1; ring
    have hcop : d.Coprime l := by
      rw [Nat.coprime_comm]
      apply (Nat.Prime.coprime_iff_not_dvd hl).2
      intro h'
      have := Nat.le_of_dvd (by omega) h'
      omega
    obtain ⟨u, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hl.one_lt
    have h6 := period hf _ d h4 u 0
    have h7 := period hf _ l hlj (d * u / l) 1
    have h8 : l * (d * u / l) + 1 = d * u := by rw [← hu.2]; exact Nat.div_add_mod _ _
    rw [h8] at h7
    apply hj0
    have := dvd_sub h6 h7
    simpa using this
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hle : l ≤ p := by
    have hinj : Set.InjOn (fun t => (z t : ZMod p)) (range l : Set ℕ) := by
      intro s hs t ht hst
      have hs := mem_range.1 (mem_coe.1 hs)
      have ht := mem_range.1 (mem_coe.1 ht)
      have key : ∀ s t, (z s : ZMod p) = z t → (p : ℤ) ^ j ∣ f^[t] 0 - f^[s] 0 := by
        intro s t hst
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hst
        rw [hz, hz, ← mul_sub, hi, pow_succ]
        exact mul_dvd_mul_left _ hst
      simp only at hst
      rcases lt_trichotomy s t with h | h | h
      · exact absurd (key s t hst) (hdist s t h ht)
      · exact h
      · exact absurd (key t s hst.symm) (hdist t s h hs)
    have := card_le_card_of_injOn (t := (univ : Finset (ZMod p))) _ (fun _ _ => mem_coe.2 (mem_univ _)) hinj
    rwa [card_range, card_univ, ZMod.card] at this
  -- step 5
  have hpn : p ∣ n := (dvd_pow_self p hjpos.ne').trans hjn
  exact ⟨p, l, hp, hl, hpn, lt_of_le_of_ne hle (fun h => hln (h ▸ hpn)), hln⟩

lemma desc (t k : ℕ) : ∏ j ∈ range k, ((t : ℤ) - j) = (t.descFactorial k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, Nat.descFactorial_succ]
    rcases Nat.lt_or_ge t k with h | h
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp
    · push_cast [Nat.cast_sub h]; ring

lemma resp_poly (P : ℤ[X]) : Resp (fun x => P.eval x) := fun _ a b h => h.trans (sub_dvd_eval_sub a b P)

/-- Part 2: the construction. -/
lemma construct (n p q : ℕ) (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime) (hpn : p ∣ n) (hqp : q < p) :
    ∃ P : ℤ[X], (∀ k, 1 ≤ k → k < q → ¬ (n : ℤ) ∣ (fun x => P.eval x)^[k] 0) ∧
      (n : ℤ) ∣ (fun x => P.eval x)^[q] 0 := by
  obtain ⟨e, r, hr, hnr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hnr; exact hr (hnr ▸ hpn)
  have hcop : IsCoprime ((p : ℤ) ^ e) (r : ℤ) := by
    apply IsCoprime.pow_left
    exact Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hr)
  have hfac : IsCoprime ((p : ℤ) ^ e) (((q - 1).factorial : ℕ) : ℤ) := by
    apply IsCoprime.pow_left
    apply Nat.isCoprime_iff_coprime.2
    rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
    omega
  obtain ⟨s, r', hsr⟩ := hcop
  obtain ⟨s', u, hsu⟩ := hfac
  -- `r' r` is `1` modulo `p^e` and `0` modulo `r`; `u` is the inverse of `(q-1)!`
  let P : ℤ[X] := X + C (r' * r) * (1 - C (q * u) * ∏ j ∈ range (q - 1), (X - C (j : ℤ)))
  have hP : ∀ x : ℤ, P.eval x = x + r' * r * (1 - q * u * ∏ j ∈ range (q - 1), (x - j)) := by
    intro x; simp [P, eval_prod]
  have hq2 := hq.two_le
  have hr0 : ∀ k, (r : ℤ) ∣ (fun x => P.eval x)^[k] 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h := hP ((fun x => P.eval x)^[k] 0)
      show (r : ℤ) ∣ P.eval ((fun x => P.eval x)^[k] 0)
      rw [h]
      exact dvd_add ih (((dvd_mul_left _ _)).mul_right _)
  have hstep : ∀ t : ℕ, (p : ℤ) ^ e ∣ P.eval (t : ℤ) - (t + 1 - q * u * ((t.descFactorial (q - 1) : ℕ) : ℤ)) := by
    intro t
    rw [hP, desc]
    refine ⟨-s * (1 - q * u * ((t.descFactorial (q - 1) : ℕ) : ℤ)), ?_⟩
    linear_combination (1 - q * u * ((t.descFactorial (q - 1) : ℕ) : ℤ)) * hsr
  have hk : ∀ k, k ≤ q - 1 → (p : ℤ) ^ e ∣ (fun x => P.eval x)^[k] 0 - k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := resp_poly P _ _ _ (ih (by omega))
      have h2 := hstep k
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)] at h2
      rw [Function.iterate_succ_apply']
      have := dvd_add h1 h2
      convert this using 1; push_cast; ring
  refine ⟨P, fun k h1 h2 h3 => ?_, ?_⟩
  · have h4 := hk k (by omega)
    have h5 : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hpn
    have h6 : (p : ℤ) ∣ (k : ℤ) := by
      have := dvd_sub (h5.trans h3) ((dvd_pow_self _ he).trans h4)
      convert this using 1; ring
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 h6)
    omega
  · rw [hnr]; push_cast
    apply IsCoprime.mul_dvd ⟨s, r', hsr⟩ _ (hr0 q)
    have h1 := resp_poly P _ _ _ (hk (q - 1) le_rfl)
    have h2 := hstep (q - 1)
    rw [Nat.descFactorial_self] at h2
    have h3 : (fun x => P.eval x)^[q] 0 = P.eval ((fun x => P.eval x)^[q - 1] 0) := by
      conv_lhs => rw [show q = q - 1 + 1 by omega, Function.iterate_succ_apply']
    rw [h3]
    have h4 : (((q - 1 : ℕ) : ℤ)) + 1 = q := by push_cast [Nat.cast_sub hq.one_le]; ring
    have h5 : (p : ℤ) ^ e ∣ ((q - 1 : ℕ) : ℤ) + 1 - q * u * (((q - 1).factorial : ℕ) : ℤ) :=
      ⟨q * s', by rw [h4]; linear_combination (-(q : ℤ)) * hsu⟩
    have := dvd_add (dvd_add h1 h2) h5
    convert this using 1; ring

/-- USA TST 2020 Problem 5. For an integer `n ≥ 2` there are an integer `m > 1` with `gcd(m, n) = 1`
and an integer polynomial `P` such that `P(0), P^2(0), ..., P^(m-1)(0)` are not divisible by `n` but
`P^m(0)` is (`P^k` is the `k`-fold iterate), exactly when some prime `p` divides `n` while some
smaller prime `q` does not. -/
theorem tst2020_p5 (n : ℕ) (hn : 2 ≤ n) :
    (∃ (m : ℕ) (P : ℤ[X]), 1 < m ∧ Nat.gcd m n = 1 ∧
      (∀ k, 1 ≤ k → k < m → ¬ (n : ℤ) ∣ (fun x => P.eval x)^[k] 0) ∧
      (n : ℤ) ∣ (fun x => P.eval x)^[m] 0) ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q < p ∧ ¬ q ∣ n := by
  constructor
  · rintro ⟨m, P, hm, hmn, h1, h2⟩
    -- step 1
    obtain ⟨l, hl, w, hw⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hw0 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hln : ¬ l ∣ n := by
      intro h
      have := Nat.dvd_gcd (Dvd.intro w hw.symm) h
      rw [hmn] at this
      exact hl.one_lt.ne' (Nat.dvd_one.1 this)
    apply gap ((fun x => P.eval x)^[w]) ((resp_poly P).iter w) n l hl hln
    · exact h1 w hw0 (by rw [hw]; nlinarith [hl.one_lt])
    · rw [← Function.iterate_mul, mul_comm, ← hw]; exact h2
  · rintro ⟨p, q, hp, hq, hpn, hqp, hqn⟩
    obtain ⟨P, h1, h2⟩ := construct n p q (by omega) hp hq hpn hqp
    exact ⟨q, P, hq.one_lt, (Nat.Prime.coprime_iff_not_dvd hq).2 hqn, h1, h2⟩

#print axioms tst2020_p5
