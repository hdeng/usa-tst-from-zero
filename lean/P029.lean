import Mathlib

open Finset

/-- The sequence of the problem, extended by `0` at the index `0`. -/
def ext0 (a : ℕ → ℕ) (n : ℕ) : ℤ := if n = 0 then 0 else a n

/-- The jumps. -/
def jump (a : ℕ → ℕ) (n : ℕ) : ℤ := ext0 a n - ext0 a (n - 1)

/-- The recursion, with a sum of any sufficient length. -/
lemma rec_ext (a : ℕ → ℕ) (h1 : a 1 = 1)
    (h : ∀ n, 1 < n → a n = ∑ k ∈ Icc 2 n, a (n / k) + 1) (n K : ℕ) (hn : 0 < n) (hK : n ≤ K) :
    ext0 a n = ∑ k ∈ Icc 2 K, ext0 a (n / k) + 1 := by
  have h2 : ∑ k ∈ Icc 2 K, ext0 a (n / k) = ∑ k ∈ Icc 2 n, ext0 a (n / k) := by
    symm
    apply sum_subset (Icc_subset_Icc_right hK)
    intro k hk hk'
    have : n / k = 0 := by
      apply Nat.div_eq_of_lt
      simp only [mem_Icc, not_and, not_le] at hk hk'
      exact hk' hk.1
    rw [this]; simp [ext0]
  rw [h2]
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · rw [ext0, ite_eq_right hn.ne', h n hn1]
    push_cast
    congr 1
    apply sum_congr rfl
    intro k hk
    have hk := mem_Icc.1 hk
    have : n / k ≠ 0 := (Nat.div_pos hk.2 (by omega)).ne'
    rw [ext0, ite_eq_right this]
  · have : n = 1 := by omega
    subst this
    simp [ext0, h1]

/-- Step 1: `2 b_n` is the sum of `b_d` over all divisors `d` of `n`. -/
lemma jump_sum (a : ℕ → ℕ) (h1 : a 1 = 1)
    (h : ∀ n, 1 < n → a n = ∑ k ∈ Icc 2 n, a (n / k) + 1) (n : ℕ) (hn : 1 < n) :
    ∑ d ∈ n.divisors, jump a d = 2 * jump a n := by
  have e1 := rec_ext a h1 h n n (by omega) le_rfl
  have e2 := rec_ext a h1 h (n - 1) n (by omega) (by omega)
  have e3 : jump a n = ∑ k ∈ Icc 2 n, (ext0 a (n / k) - ext0 a ((n - 1) / k)) := by
    rw [jump, e1, e2, sum_sub_distrib]; ring
  have e4 : ∀ k ∈ Icc 2 n, ext0 a (n / k) - ext0 a ((n - 1) / k)
      = if k ∣ n then jump a (n / k) else 0 := by
    intro k _
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.succ_div]
    split_ifs
    · rw [jump, Nat.add_sub_cancel]
    · simp
  rw [sum_congr rfl e4, ← sum_filter] at e3
  have e5 : (Icc 2 n).filter (· ∣ n) = n.divisors.erase 1 := by
    ext k
    simp only [mem_filter, mem_Icc, mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨h2, h3⟩; exact ⟨by omega, h3, by omega⟩
    · rintro ⟨h2, h3, h4⟩
      have := Nat.le_of_dvd (by omega) h3
      have := Nat.pos_of_dvd_of_pos h3 (by omega)
      exact ⟨by omega, h3⟩
  rw [e5] at e3
  have e6 := add_sum_erase n.divisors (fun k => jump a (n / k))
    (Nat.one_mem_divisors.2 (by omega : n ≠ 0))
  rw [← e3, Nat.sum_div_divisors, Nat.div_one] at e6
  rw [← e6]; ring

/-- Step 2: if `p ^ (s+1)` divides `n` then `2 ^ s` divides `b_n`. -/
lemma jump_dvd (a : ℕ → ℕ) (h1 : a 1 = 1)
    (h : ∀ n, 1 < n → a n = ∑ k ∈ Icc 2 n, a (n / k) + 1) (p : ℕ) (hp : p.Prime) :
    ∀ n, 0 < n → ∀ s, p ^ (s + 1) ∣ n → (2 : ℤ) ^ s ∣ jump a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn s hs
  rcases s with _ | s
  · simp
  obtain ⟨N, hN⟩ : p ∣ n := (dvd_pow_self p (by omega)).trans hs
  have hp1 := hp.one_lt
  have hsN : p ^ (s + 1) ∣ N := by
    rw [hN, pow_succ'] at hs
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos hs
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hNp : p ≤ N := (Nat.le_of_dvd hN0 ((dvd_pow_self p (by omega)).trans hsN))
  have hNn : N < n := by rw [hN]; nlinarith
  have e1 := jump_sum a h1 h n (by omega)
  have e2 := jump_sum a h1 h N (by omega)
  have hsub : N.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn.ne' ⟨p, by rw [hN, mul_comm]⟩
  have hnm : n ∈ n.divisors \ N.divisors := by
    rw [mem_sdiff]
    refine ⟨Nat.mem_divisors_self n hn.ne', fun h' => ?_⟩
    have := Nat.le_of_dvd hN0 (Nat.dvd_of_mem_divisors h')
    omega
  rw [← sum_sdiff hsub, ← add_sum_erase _ _ hnm, e2] at e1
  have e3 : jump a n = 2 * jump a N + ∑ d ∈ (n.divisors \ N.divisors).erase n, jump a d := by
    linarith
  rw [e3]
  apply dvd_add
  · rw [pow_succ']; exact mul_dvd_mul_left 2 (ih N hNn hN0 s hsN)
  · apply dvd_sum
    intro d hd
    simp only [mem_erase, mem_sdiff, Nat.mem_divisors] at hd
    obtain ⟨hdn, ⟨hd1, _⟩, hd2⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd1 hn
    apply ih d (lt_of_le_of_ne (Nat.le_of_dvd hn hd1) hdn) hd0
    obtain ⟨e, he⟩ := hd1
    have hpe : ¬ p ∣ e := by
      rintro ⟨f, rfl⟩
      apply hd2
      refine ⟨⟨f, ?_⟩, hN0.ne'⟩
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← hN, he]; ring
    have hcop : (p ^ (s + 1 + 1)).Coprime e := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).pow_left _
    rw [he] at hs
    exact hcop.dvd_of_dvd_mul_right hs

/-- Step 3: `M` consecutive numbers, arbitrarily far out, with prescribed high prime powers. -/
lemma consecutive (L M B : ℕ) : ∃ c, B ≤ c ∧ ∀ i ∈ Icc 1 M, (Nat.nth Nat.Prime i) ^ (L + 1) ∣ c + i := by
  have hpr : ∀ i, (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset
    (fun i => ((Nat.nth Nat.Prime i) ^ (L + 1) - 1) * i) (fun i => (Nat.nth Nat.Prime i) ^ (L + 1))
    (Icc 1 M) (fun i _ => (pow_pos (hpr i).pos _).ne')
    (fun i _ j _ hij => by
      apply Nat.Coprime.pow
      exact (Nat.coprime_primes (hpr i) (hpr j)).2 (fun h => hij (hinj h)))
  refine ⟨k + B * ∏ i ∈ Icc 1 M, (Nat.nth Nat.Prime i) ^ (L + 1), ?_, ?_⟩
  · have : 0 < ∏ i ∈ Icc 1 M, (Nat.nth Nat.Prime i) ^ (L + 1) :=
      prod_pos fun i _ => pow_pos (hpr i).pos _
    nlinarith
  · intro i hi
    have h1 := hk i hi
    have h2 : (Nat.nth Nat.Prime i) ^ (L + 1) ∣ k + i := by
      have h3 := h1.add_right i
      have h4 : ((Nat.nth Nat.Prime i) ^ (L + 1) - 1) * i + i = (Nat.nth Nat.Prime i) ^ (L + 1) * i := by
        have := pow_pos (hpr i).pos (L + 1)
        obtain ⟨w, hw⟩ : ∃ w, (Nat.nth Nat.Prime i) ^ (L + 1) = w + 1 := ⟨_, (Nat.succ_pred_eq_of_pos this).symm⟩
        rw [hw]; simp; ring
      rw [h4] at h3
      exact (h3.dvd_iff dvd_rfl).2 (dvd_mul_right _ _)
    have h5 : (Nat.nth Nat.Prime i) ^ (L + 1) ∣ B * ∏ i ∈ Icc 1 M, (Nat.nth Nat.Prime i) ^ (L + 1) :=
      (dvd_prod_of_mem (fun i => (Nat.nth Nat.Prime i) ^ (L + 1)) hi).mul_left B
    have := dvd_add h2 h5
    convert this using 1; ring

/-- The statement for a general power of two. -/
lemma general (L : ℕ) (a : ℕ → ℕ) (h1 : a 1 = 1)
    (h : ∀ n, 1 < n → a n = ∑ k ∈ Icc 2 n, a (n / k) + 1) :
    {n : ℕ | 0 < n ∧ a n ≡ n [MOD 2 ^ L]}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨c, hcB, hc⟩ := consecutive L (2 ^ L) B
  have hconst : ∀ j ≤ 2 ^ L, ((2 ^ L : ℕ) : ℤ) ∣ ext0 a (c + j) - ext0 a c := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h2 := jump_dvd a h1 h _ (Nat.prime_nth_prime (j + 1)) (c + (j + 1)) (by omega) L
        (hc (j + 1) (mem_Icc.2 ⟨by omega, hj⟩))
      have h3 := ih (by omega)
      rw [jump, show c + (j + 1) - 1 = c + j by omega] at h2
      have h4 := dvd_add h2 (by push_cast at h3; exact h3)
      push_cast
      convert h4 using 1; ring
  have hM : (0 : ℤ) < ((2 ^ L : ℕ) : ℤ) := by positivity
  set r := (ext0 a c - (c + 1)) % ((2 ^ L : ℕ) : ℤ) with hr
  have hr0 := Int.emod_nonneg (ext0 a c - (c + 1)) hM.ne'
  have hr1 := Int.emod_lt_of_pos (ext0 a c - (c + 1)) hM
  rw [← hr] at hr0 hr1
  obtain ⟨t, ht⟩ : ∃ t : ℕ, r = t := ⟨r.toNat, (Int.toNat_of_nonneg hr0).symm⟩
  have ht1 : t + 1 ≤ 2 ^ L := by
    have : (t : ℤ) < ((2 ^ L : ℕ) : ℤ) := by rw [← ht]; exact hr1
    omega
  refine ⟨c + (t + 1), ⟨by omega, ?_⟩, by omega⟩
  have h2 := hconst (t + 1) ht1
  have h3 : ext0 a (c + (t + 1)) = a (c + (t + 1)) := by rw [ext0, ite_eq_right (by omega)]
  rw [h3] at h2
  have h4 : ((2 ^ L : ℕ) : ℤ) ∣ (ext0 a c - (c + 1)) - t := by
    rw [← ht, hr]; exact Int.dvd_self_sub_emod
  apply (Nat.modEq_iff_dvd.2 _).symm
  have h5 := dvd_add h2 h4
  convert h5 using 1; push_cast; ring

/-- USA TST 2010 Problem 5. Let `a_1 = 1` and
`a_n = a_⌊n/2⌋ + a_⌊n/3⌋ + ... + a_⌊n/n⌋ + 1` for `n > 1`. Then there are infinitely many positive `n`
with `a_n ≡ n (mod 2^2010)`. (The value `a 0`, which the problem does not have, is not used.) -/
theorem tst2010_p5 (a : ℕ → ℕ) (h1 : a 1 = 1)
    (h : ∀ n, 1 < n → a n = ∑ k ∈ Icc 2 n, a (n / k) + 1) :
    {n : ℕ | 0 < n ∧ a n ≡ n [MOD 2 ^ 2010]}.Infinite := general 2010 a h1 h

/-- A sequence as in the problem exists. -/
def theSeq (n : ℕ) : ℕ :=
  if h : 1 < n then ∑ k ∈ (Icc 2 n).attach, theSeq (n / k.1) + 1 else 1
termination_by n
decreasing_by
  have := mem_Icc.1 k.2
  exact Nat.div_lt_self (by omega) (by omega)

example : ∃ a : ℕ → ℕ, a 1 = 1 ∧ ∀ n, 1 < n → a n = ∑ k ∈ Icc 2 n, a (n / k) + 1 := by
  refine ⟨theSeq, by rw [theSeq]; simp, fun n hn => ?_⟩
  rw [theSeq, dite_eq_left hn, sum_attach (Icc 2 n) (fun k => theSeq (n / k))]

#print axioms tst2010_p5
