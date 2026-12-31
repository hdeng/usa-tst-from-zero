import Mathlib

open Finset

/-- Remove the last binary digit 1: n - 2^e, where 2^e is the largest power of 2 dividing n. -/
def cut (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else if n % 2 = 1 then n - 1 else 2 * cut (n / 2)
termination_by n
decreasing_by omega

lemma cut_odd (j : ℕ) : cut (2 * j + 1) = 2 * j := by
  rw [cut, dite_eq_right (by omega), ite_eq_left (by omega)]; rfl

lemma cut_even (j : ℕ) (hj : 0 < j) : cut (2 * j) = 2 * cut j := by
  rw [cut, dite_eq_right (by omega), ite_eq_right (by omega), Nat.mul_div_cancel_left _ (by omega)]

lemma cut_eq : ∀ e n : ℕ, 0 < n → 2 ^ e ∣ n → ¬ 2 ^ (e + 1) ∣ n → cut n = n - 2 ^ e := by
  intro e
  induction e with
  | zero =>
    intro n hn _ h
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by simp at h; omega⟩
    rw [cut_odd]; rfl
  | succ e ih =>
    intro n hn h1 h2
    obtain ⟨j, rfl⟩ : 2 ∣ n := (dvd_pow_self 2 (by omega)).trans h1
    have hj : 0 < j := by omega
    rw [pow_succ, mul_comm] at h1 h2
    rw [cut_even j hj, ih j hj (Nat.dvd_of_mul_dvd_mul_left (by omega) h1)
      (fun h => h2 (Nat.mul_dvd_mul_left 2 h)), pow_succ]
    omega

/-- The numbers c at n, at n without its last 1, at n without its last two 1s, … -/
def tower (c : ℕ → ℕ) : ℕ → ℕ → ℤ
  | 0, n => c n
  | k + 1, n => if n = 0 then 0 else tower c k (cut n)

section
variable (c : ℕ → ℕ) (h0 : c 0 = 1) (hodd : ∀ n, c (2 * n + 1) = c n)
  (heven : ∀ n, 0 < n → c (2 * n) = c n + c (cut n))
include h0 hodd heven

lemma tower_even (k : ℕ) : ∀ j, tower c k (2 * j) = tower c k j + tower c (k + 1) j := by
  induction k with
  | zero =>
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [tower]
    · simp only [tower]
      rw [ite_eq_right (by omega), heven j hj]; push_cast; rfl
  | succ k ih =>
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [tower]
    · have e : ∀ i, 0 < i → ∀ k, tower c (k + 1) i = tower c k (cut i) := fun i hi k => by
        simp only [tower]; rw [ite_eq_right (by omega)]
      rw [e _ (by omega), cut_even j hj, ih, e j hj, e j hj]

lemma tower_odd (k j : ℕ) : tower c (k + 1) (2 * j + 1) = tower c k j + tower c (k + 1) j := by
  rw [← tower_even c h0 hodd heven]
  simp only [tower]
  rw [ite_eq_right (by omega), cut_odd]

/-- The sums of the towers are differences of neighbors in a row of Pascal's triangle. -/
lemma tower_sum (n : ℕ) : ∀ k, ∑ i ∈ range (2 ^ n), tower c k i =
    ((2 * n + 1).choose (n + 1 + k) : ℤ) - (2 * n + 1).choose (n + 2 + k) := by
  have split : ∀ (f : ℕ → ℤ) N, ∑ i ∈ range (2 * N), f i =
      ∑ j ∈ range N, f (2 * j) + ∑ j ∈ range N, f (2 * j + 1) := by
    intro f N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, sum_range_succ]
      ring
  induction n with
  | zero =>
    intro k
    rcases k with _ | k
    · simp [tower, h0]
    · have : Nat.choose 1 (2 + (k + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [tower, Nat.choose_eq_zero_of_lt, this]
  | succ n ih =>
    intro k
    have pas : ∀ i, ((2 * (n + 1) + 1).choose (i + 2) : ℤ) =
        (2 * n + 1).choose i + 2 * (2 * n + 1).choose (i + 1) + (2 * n + 1).choose (i + 2) := by
      intro i
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Nat.choose_succ_succ' (2 * n + 1 + 1),
        Nat.choose_succ_succ' (2 * n + 1), Nat.choose_succ_succ' (2 * n + 1)]
      push_cast; ring
    rw [pow_succ, mul_comm, split]
    simp only [tower_even c h0 hodd heven, sum_add_distrib]
    rcases k with _ | k
    · have e : ∀ j, tower c 0 (2 * j + 1) = tower c 0 j := fun j => by simp only [tower, hodd]
      simp only [e, ih]
      have p1 := pas n
      have p2 := pas (n + 1)
      have hs : (2 * n + 1).choose n = (2 * n + 1).choose (n + 1) :=
        (Nat.choose_symm_half n).symm
      rw [hs] at p1
      simp only [add_zero, zero_add]
      rw [show n + 1 + 1 = n + 2 by ring, show n + 1 + 2 = n + 3 by ring] at *
      rw [show n + 2 + 1 = n + 3 by ring]
      rw [p1, p2]; ring
    · simp only [tower_odd c h0 hodd heven, sum_add_distrib, ih]
      have p1 := pas (n + 1 + k)
      have p2 := pas (n + 2 + k)
      rw [show n + 1 + 1 + (k + 1) = n + 1 + k + 2 by ring,
        show n + 1 + 2 + (k + 1) = n + 2 + k + 2 by ring, p1, p2]
      ring_nf
end

/-- USA TST 2011 Problem 5. Let c 0 = 1, c (2n+1) = c n for n ≥ 0, and
c (2n) = c n + c (n - 2^e) for n > 0, where e is the largest number such that 2^e divides n.
Then c 0 + c 1 + … + c (2^n - 1) = 1/(n+2) · C(2n+2, n+1). -/
theorem tst2011_p5 (c : ℕ → ℕ) (h0 : c 0 = 1) (hodd : ∀ n, c (2 * n + 1) = c n)
    (heven : ∀ n, 0 < n → ∀ e, 2 ^ e ∣ n → ¬ 2 ^ (e + 1) ∣ n → c (2 * n) = c n + c (n - 2 ^ e))
    (n : ℕ) :
    ((∑ i ∈ range (2 ^ n), c i : ℕ) : ℚ) = 1 / (n + 2) * (2 * n + 2).choose (n + 1) := by
  have heven' : ∀ n, 0 < n → c (2 * n) = c n + c (cut n) := by
    intro n hn
    obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have h1 : 2 ^ e ∣ n := he ▸ Dvd.intro _ rfl
    have h2 : ¬ 2 ^ (e + 1) ∣ n := by
      intro h
      rw [he, pow_succ] at h
      have := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega)) h
      rw [Nat.odd_iff] at hm; omega
    rw [cut_eq e n hn h1 h2]; exact heven n hn e h1 h2
  have h := tower_sum c h0 hodd heven' n 0
  simp only [tower, add_zero] at h
  have h' : ((∑ i ∈ range (2 ^ n), c i : ℕ) : ℚ) =
      (2 * n + 1).choose (n + 1) - (2 * n + 1).choose (n + 2) := by
    have := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at this ⊢; exact this
  have e1 : ((2 * n + 1).choose (n + 2) : ℚ) * (n + 2) = (2 * n + 1).choose (n + 1) * n := by
    have := Nat.choose_succ_right_eq (2 * n + 1) (n + 1)
    rw [show 2 * n + 1 - (n + 1) = n by omega] at this
    exact_mod_cast this
  have e2 : ((2 * n + 2).choose (n + 1) : ℚ) = 2 * (2 * n + 1).choose (n + 1) := by
    have := Nat.choose_succ_succ' (2 * n + 1) n
    have hs : (2 * n + 1).choose n = (2 * n + 1).choose (n + 1) := (Nat.choose_symm_half n).symm
    rw [hs] at this
    rw [show 2 * n + 2 = 2 * n + 1 + 1 by ring, this]; push_cast; ring
  have hn : (n : ℚ) + 2 ≠ 0 := by positivity
  rw [h', e2]
  field_simp
  linear_combination -e1

/-- The recursion defines a sequence, so the conditions above can be satisfied. -/
def cseq (n : ℕ) : ℕ :=
  if h : n = 0 then 1 else if n % 2 = 1 then cseq (n / 2)
  else cseq (n / 2) + cseq (min (cut (n / 2)) (n / 2))
termination_by n
decreasing_by all_goals omega

theorem tst2011_p5_example : ∃ c : ℕ → ℕ, c 0 = 1 ∧ (∀ n, c (2 * n + 1) = c n) ∧
    ∀ n, 0 < n → ∀ e, 2 ^ e ∣ n → ¬ 2 ^ (e + 1) ∣ n → c (2 * n) = c n + c (n - 2 ^ e) := by
  refine ⟨cseq, by rw [cseq]; rfl, fun n => ?_, fun n hn e h1 h2 => ?_⟩
  · conv_lhs => rw [cseq]
    rw [dite_eq_right (by omega), ite_eq_left (by omega), show (2 * n + 1) / 2 = n by omega]
  · conv_lhs => rw [cseq]
    rw [dite_eq_right (by omega), ite_eq_right (by omega), show 2 * n / 2 = n by omega,
      cut_eq e n hn h1 h2, min_eq_left (Nat.sub_le _ _)]

#print axioms tst2011_p5
