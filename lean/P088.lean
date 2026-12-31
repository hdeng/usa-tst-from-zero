import Mathlib

open Finset

/-- The numbers Alice tells Bob agree for S and T: for every real c, equally many points on the
horizontal line y = c, on the vertical line x = c, on the line y = -x + c of slope -1 and on the
line y = x + c of slope 1. -/
def SameCounts (S T : Finset (ℤ × ℤ)) : Prop :=
  ∀ c : ℝ, #{p ∈ S | (p.2 : ℝ) = c} = #{p ∈ T | (p.2 : ℝ) = c} ∧
    #{p ∈ S | (p.1 : ℝ) = c} = #{p ∈ T | (p.1 : ℝ) = c} ∧
    #{p ∈ S | (p.2 : ℝ) = -p.1 + c} = #{p ∈ T | (p.2 : ℝ) = -p.1 + c} ∧
    #{p ∈ S | (p.2 : ℝ) = p.1 + c} = #{p ∈ T | (p.2 : ℝ) = p.1 + c}

/-- Equal line counts give equal sums of any function that is constant along the lines. -/
lemma sum_eq (S T : Finset (ℤ × ℤ)) (g : ℤ × ℤ → ℤ)
    (h : ∀ c : ℤ, #{p ∈ S | g p = c} = #{p ∈ T | g p = c}) (f : ℤ → ℤ) :
    ∑ p ∈ S, f (g p) = ∑ p ∈ T, f (g p) := by
  rw [sum_comp f g, sum_comp f g]
  have : S.image g = T.image g := by
    ext c
    have e : ∀ U : Finset (ℤ × ℤ), c ∈ U.image g ↔ 0 < #{p ∈ U | g p = c} := by
      intro U
      rw [card_pos, mem_image]
      constructor
      · rintro ⟨p, hp, hc⟩; exact ⟨p, mem_filter.mpr ⟨hp, hc⟩⟩
      · rintro ⟨p, hp⟩; exact ⟨p, mem_filter.mp hp⟩
    rw [e, e, h]
  rw [this]
  exact sum_congr rfl fun c _ => by rw [h]

/-- USA TST 2018 Problem 6. Let S be the set of all lattice points with m ≤ x² + y² ≤ n, where m
and n are positive integers. If a finite set T of lattice points gives the same line counts as S,
then T = S. So the counts determine S among all finite sets of lattice points, and Bob can win. -/
theorem tst2018_p6 (m n : ℤ) (_hm : 0 < m) (_hn : 0 < n) (S : Finset (ℤ × ℤ))
    (hS : ∀ p : ℤ × ℤ, p ∈ S ↔ m ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ n)
    (T : Finset (ℤ × ℤ)) (h : SameCounts S T) : T = S := by
  have hy := sum_eq S T (fun p => p.2) fun c => by
    have := (h c).1; simpa only [Int.cast_inj] using this
  have hx := sum_eq S T (fun p => p.1) fun c => by
    have := (h c).2.1; simpa only [Int.cast_inj] using this
  have hs := sum_eq S T (fun p => p.1 + p.2) fun c => by
    have := (h c).2.2.1
    have e : ∀ p : ℤ × ℤ, ((p.2 : ℝ) = -p.1 + c) ↔ p.1 + p.2 = c := by
      intro p
      rw [show ((p.2 : ℝ) = -p.1 + c) ↔ ((p.2 : ℝ) = ((-p.1 + c : ℤ) : ℝ)) by push_cast; rfl,
        Int.cast_inj]
      omega
    simpa only [e] using this
  have hd := sum_eq S T (fun p => p.2 - p.1) fun c => by
    have := (h c).2.2.2
    have e : ∀ p : ℤ × ℤ, ((p.2 : ℝ) = p.1 + c) ↔ p.2 - p.1 = c := by
      intro p
      rw [show ((p.2 : ℝ) = p.1 + c) ↔ ((p.2 : ℝ) = ((p.1 + c : ℤ) : ℝ)) by push_cast; rfl,
        Int.cast_inj]
      omega
    simpa only [e] using this
  have hcard : #S = #T := by
    have := hx fun _ => 1
    simpa using this
  -- the score (s - m)(s - n) with s = x² + y² has the same total on S and on T
  have hF : ∑ p ∈ S, (p.1 ^ 2 + p.2 ^ 2 - m) * (p.1 ^ 2 + p.2 ^ 2 - n)
      = ∑ p ∈ T, (p.1 ^ 2 + p.2 ^ 2 - m) * (p.1 ^ 2 + p.2 ^ 2 - n) := by
    have e : ∀ U : Finset (ℤ × ℤ),
        6 * ∑ p ∈ U, (p.1 ^ 2 + p.2 ^ 2 - m) * (p.1 ^ 2 + p.2 ^ 2 - n) =
        ∑ p ∈ U, (4 * p.1 ^ 4 - 6 * (m + n) * p.1 ^ 2 + 6 * m * n)
        + ∑ p ∈ U, (4 * p.2 ^ 4 - 6 * (m + n) * p.2 ^ 2)
        + ∑ p ∈ U, (p.1 + p.2) ^ 4 + ∑ p ∈ U, (p.2 - p.1) ^ 4 := by
      intro U
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by ring
    have a1 := hx fun x => 4 * x ^ 4 - 6 * (m + n) * x ^ 2 + 6 * m * n
    have a2 := hy fun y => 4 * y ^ 4 - 6 * (m + n) * y ^ 2
    have a3 := hs fun z => z ^ 4
    have a4 := hd fun z => z ^ 4
    have e1 := e S
    have e2 := e T
    rw [a1, a2, a3, a4, ← e2] at e1
    linarith
  -- take away the common points
  have hF' : ∑ p ∈ S \ T, (p.1 ^ 2 + p.2 ^ 2 - m) * (p.1 ^ 2 + p.2 ^ 2 - n)
      = ∑ p ∈ T \ S, (p.1 ^ 2 + p.2 ^ 2 - m) * (p.1 ^ 2 + p.2 ^ 2 - n) := by
    have b1 := sum_inter_add_sum_sdiff S T
      (fun p => (p.1 ^ 2 + p.2 ^ 2 - m) * (p.1 ^ 2 + p.2 ^ 2 - n))
    have b2 := sum_inter_add_sum_sdiff T S
      (fun p => (p.1 ^ 2 + p.2 ^ 2 - m) * (p.1 ^ 2 + p.2 ^ 2 - n))
    rw [inter_comm] at b2
    linarith
  have hle : ∑ p ∈ S \ T, (p.1 ^ 2 + p.2 ^ 2 - m) * (p.1 ^ 2 + p.2 ^ 2 - n) ≤ 0 := by
    apply sum_nonpos
    intro p hp
    have := (hS p).mp (mem_sdiff.mp hp).1
    nlinarith
  have hTS : T \ S = ∅ := by
    by_contra hne
    have hSe : S.Nonempty := by
      rw [← card_pos, hcard, card_pos]
      obtain ⟨p, hp⟩ := ne_empty_iff_nonempty.mp hne
      exact ⟨p, (mem_sdiff.mp hp).1⟩
    obtain ⟨q, hq⟩ := hSe
    have hmn := (hS q).mp hq
    have : 0 < ∑ p ∈ T \ S, (p.1 ^ 2 + p.2 ^ 2 - m) * (p.1 ^ 2 + p.2 ^ 2 - n) := by
      apply sum_pos _ (ne_empty_iff_nonempty.mp hne)
      intro p hp
      have h1 : ¬ _ := fun h => (mem_sdiff.mp hp).2 ((hS p).mpr h)
      rcases lt_or_ge (p.1 ^ 2 + p.2 ^ 2) m with h2 | h2
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · have : n < p.1 ^ 2 + p.2 ^ 2 := by
          by_contra h3; exact h1 ⟨h2, not_lt.mp h3⟩
        exact mul_pos (by linarith) (by linarith)
    linarith
  exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp hTS) hcard.le

#print axioms tst2018_p6
