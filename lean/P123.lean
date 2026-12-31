import Mathlib

open Finset

/-- The sign of the term with index `k`. -/
def term (p a k : ℕ) : ℤ := (-1) ^ ((a - 1) * k / p + a * k / p)

lemma term_cases (p a k : ℕ) : term p a k = 1 ∨ term p a k = -1 := neg_one_pow_eq_or ℤ _

/-- `k` is bad (sign `-1`) exactly when some multiple of `p` lies strictly between
`(a - 1) k` and `a k`. -/
lemma bad_iff (p a k : ℕ) (hp : p.Prime) (ha : 0 < a) (hap : a < p) (hk : 0 < k) (hkp : k < p) :
    term p a k = -1 ↔ ∃ s, (a - 1) * k < s * p ∧ s * p < a * k := by
  have hp0 := hp.pos
  have hak : a * k = (a - 1) * k + k := by
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    simp; ring
  have h1 : (a - 1) * k / p ≤ a * k / p := Nat.div_le_div_right (by omega)
  have h2 : a * k / p ≤ (a - 1) * k / p + 1 := by
    rw [← Nat.add_div_right _ hp0]
    exact Nat.div_le_div_right (by omega)
  have hnd : ¬ p ∣ a * k := by
    rw [hp.dvd_mul]
    rintro (h | h)
    · exact absurd (Nat.le_of_dvd ha h) (by omega)
    · exact absurd (Nat.le_of_dvd hk h) (by omega)
  constructor
  · intro h
    have h3 : a * k / p = (a - 1) * k / p + 1 := by
      by_contra hne
      have h4 : a * k / p = (a - 1) * k / p := by omega
      rw [term, h4, ← two_mul, pow_mul] at h
      norm_num at h
    refine ⟨a * k / p, ?_, ?_⟩
    · rw [← Nat.div_lt_iff_lt_mul hp0]; omega
    · refine lt_of_le_of_ne (Nat.div_mul_le_self _ _) (fun h4 => hnd ⟨a * k / p, ?_⟩)
      rw [mul_comm p]; exact h4.symm
  · rintro ⟨s, h3, h4⟩
    have h5 : (a - 1) * k / p < s := by rwa [Nat.div_lt_iff_lt_mul hp0]
    have h6 : s ≤ a * k / p := by rw [Nat.le_div_iff_mul_le hp0]; exact h4.le
    have h7 : a * k / p = (a - 1) * k / p + 1 := by omega
    rw [term, h7, show (a - 1) * k / p + ((a - 1) * k / p + 1) = 2 * ((a - 1) * k / p) + 1 by ring,
      pow_succ, pow_mul]
    norm_num

/-- Bad plus bad is bad. -/
lemma bad_add (p a i j : ℕ) (hp : p.Prime) (ha : 0 < a) (hap : a < p) (hi : 0 < i) (hj : 0 < j)
    (hij : i + j ≤ p) (h1 : term p a i = -1) (h2 : term p a j = -1) :
    i + j < p ∧ term p a (i + j) = -1 := by
  obtain ⟨s, s1, s2⟩ := (bad_iff p a i hp ha hap hi (by omega)).1 h1
  obtain ⟨t, t1, t2⟩ := (bad_iff p a j hp ha hap hj (by omega)).1 h2
  have u1 : (a - 1) * (i + j) < (s + t) * p := by rw [mul_add, add_mul]; omega
  have u2 : (s + t) * p < a * (i + j) := by rw [mul_add, add_mul]; omega
  have hlt : i + j < p := by
    refine lt_of_le_of_ne hij (fun h => ?_)
    rw [h] at u1 u2
    have v1 := lt_of_mul_lt_mul_right u1 (Nat.zero_le _)
    have v2 := lt_of_mul_lt_mul_right u2 (Nat.zero_le _)
    omega
  exact ⟨hlt, (bad_iff p a (i + j) hp ha hap (by omega) hlt).2 ⟨s + t, u1, u2⟩⟩

/-- If `b + 1` is good, reflection `k ↦ b + 1 - k` pairs each bad index with a good one. -/
lemma good_next (p a b : ℕ) (hp : p.Prime) (ha : 0 < a) (hap : a < p) (hb : b < p)
    (h : b + 1 = p ∨ term p a (b + 1) = 1) : 0 ≤ ∑ k ∈ Icc 1 b, term p a k := by
  have hrefl : ∑ k ∈ Icc 1 b, term p a (b + 1 - k) = ∑ k ∈ Icc 1 b, term p a k := by
    apply sum_nbij' (fun k => b + 1 - k) (fun k => b + 1 - k)
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k _; rfl
  have h2 : 0 ≤ ∑ k ∈ Icc 1 b, (term p a k + term p a (b + 1 - k)) := by
    apply sum_nonneg
    intro k hk
    simp only [mem_Icc] at hk
    rcases term_cases p a k with h1 | h1 <;> rcases term_cases p a (b + 1 - k) with h2 | h2 <;>
      rw [h1, h2] <;> try norm_num
    exfalso
    have h3 := bad_add p a k (b + 1 - k) hp ha hap (by omega) (by omega) (by omega) h1 h2
    rw [show k + (b + 1 - k) = b + 1 by omega] at h3
    rcases h with h | h
    · omega
    · rw [h] at h3; norm_num at h3
  rw [sum_add_distrib, hrefl] at h2
  linarith

/-- USA TST 2026 Problem 2. Let `p` be a prime and `a, b` positive integers less than `p`. Then
`∑_{k=1}^{b} (-1)^(⌊(a-1)k/p⌋ + ⌊ak/p⌋) ≥ 0`. (For natural numbers `/` is the floor of the
quotient, and `a - 1` is the usual difference because `a ≥ 1`.) -/
theorem tst2026_p2 (p a b : ℕ) (hp : p.Prime) (ha : 0 < a) (hap : a < p) (hb : 0 < b)
    (hbp : b < p) :
    0 ≤ ∑ k ∈ Finset.Icc 1 b, (-1 : ℤ) ^ ((a - 1) * k / p + a * k / p) := by
  have key : ∀ d b, b + 1 + d = p → 0 ≤ ∑ k ∈ Icc 1 b, term p a k := by
    intro d
    induction d with
    | zero => intro b h; exact good_next p a b hp ha hap (by omega) (Or.inl (by omega))
    | succ d ih =>
      intro b h
      rcases term_cases p a (b + 1) with h1 | h1
      · exact good_next p a b hp ha hap (by omega) (Or.inr h1)
      · have h2 := ih (b + 1) (by omega)
        rw [sum_Icc_succ_top (by omega), h1] at h2
        linarith
  exact key (p - b - 1) b (by omega)

#print axioms tst2026_p2
