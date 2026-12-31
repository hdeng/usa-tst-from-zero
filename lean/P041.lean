import Mathlib

open Finset

/-- S has no a < b < c < d with (a, c), (b, d), (a, d) in S. -/
def NoShape (S : Finset (ℕ × ℕ)) : Prop :=
  ¬ ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ (a, c) ∈ S ∧ (b, d) ∈ S ∧ (a, d) ∈ S

lemma NoShape.mono {S T : Finset (ℕ × ℕ)} (h : NoShape S) (hT : T ⊆ S) : NoShape T := by
  rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩
  exact h ⟨a, b, c, d, h1, h2, h3, hT h4, hT h5, hT h6⟩

/-- A block of m rows and m columns, all row numbers below all column numbers: mark the leftmost
cell of each row and the lowest cell of each column. -/
lemma block (S : Finset (ℕ × ℕ)) (c m : ℕ) (hS : NoShape S)
    (h : ∀ p ∈ S, c < p.1 ∧ p.1 ≤ c + m ∧ c + m < p.2 ∧ p.2 ≤ c + 2 * m) : #S ≤ 2 * m := by
  classical
  let A := {p ∈ S | ∀ q ∈ S, q.1 = p.1 → p.2 ≤ q.2}
  let B := {p ∈ S | ∀ q ∈ S, q.2 = p.2 → q.1 ≤ p.1}
  have hcov : S ⊆ A ∪ B := by
    intro p hp
    by_contra hn
    rw [mem_union, not_or] at hn
    simp only [A, B, mem_filter, hp, true_and] at hn
    push Not at hn
    obtain ⟨⟨q, hq, q1, q2⟩, ⟨r, hr, r1, r2⟩⟩ := hn
    refine hS ⟨p.1, r.1, q.2, p.2, r2, ?_, q2, ?_, ?_, hp⟩
    · have := h r hr; have := h q hq; omega
    · rw [← q1]; exact hq
    · rw [← r1]; exact hr
  have hA : #A ≤ m := by
    have : #A ≤ #(Ioc c (c + m)) := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        have := h p (mem_filter.mp hp).1
        exact mem_coe.mpr (mem_Ioc.mpr ⟨this.1, this.2.1⟩)
      · intro p hp q hq hpq
        have hp := mem_filter.mp hp
        have hq := mem_filter.mp hq
        exact Prod.ext hpq (le_antisymm (hp.2 q hq.1 hpq.symm) (hq.2 p hp.1 hpq))
    rwa [Nat.card_Ioc, Nat.add_sub_cancel_left] at this
  have hB : #B ≤ m := by
    have : #B ≤ #(Ioc (c + m) (c + 2 * m)) := by
      apply card_le_card_of_injOn Prod.snd
      · intro p hp
        have := h p (mem_filter.mp hp).1
        exact mem_coe.mpr (mem_Ioc.mpr ⟨this.2.2.1, this.2.2.2⟩)
      · intro p hp q hq hpq
        have hp := mem_filter.mp hp
        have hq := mem_filter.mp hq
        exact Prod.ext (le_antisymm (hq.2 p hp.1 hpq) (hp.2 q hq.1 hpq.symm)) hpq
    rw [Nat.card_Ioc] at this
    omega
  have := (card_le_card hcov).trans (card_union_le A B)
  omega

/-- Cutting the triangle of pairs into blocks: without the shape there are at most n · 2ⁿ pairs. -/
lemma triangle (n : ℕ) : ∀ (c : ℕ) (S : Finset (ℕ × ℕ)), NoShape S →
    (∀ p ∈ S, c < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ c + 2 ^ n) → #S ≤ n * 2 ^ n := by
  induction n with
  | zero =>
    intro c S _ h
    have : S = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      have := h p hp
      omega
    simp [this]
  | succ n ih =>
    intro c S hS h
    have e : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [e] at h ⊢
    generalize hm : 2 ^ n = m at *
    have h1 := ih c {p ∈ S | p.2 ≤ c + m} (hS.mono (filter_subset _ _)) (by
      intro p hp
      rw [mem_filter] at hp
      have := h p hp.1
      omega)
    have h2 := ih (c + m) {p ∈ S | c + m < p.1} (hS.mono (filter_subset _ _)) (by
      intro p hp
      rw [mem_filter] at hp
      have := h p hp.1
      omega)
    have h3 := block {p ∈ S | p.1 ≤ c + m ∧ c + m < p.2} c m (hS.mono (filter_subset _ _)) (by
      intro p hp
      rw [mem_filter] at hp
      have := h p hp.1
      omega)
    have hcov : S ⊆ ({p ∈ S | p.2 ≤ c + m} ∪ {p ∈ S | c + m < p.1})
        ∪ {p ∈ S | p.1 ≤ c + m ∧ c + m < p.2} := by
      intro p hp
      simp only [mem_union, mem_filter, hp, true_and]
      omega
    have h4 := (card_le_card hcov).trans (card_union_le _ _)
    have h5 := card_union_le {p ∈ S | p.2 ≤ c + m} {p ∈ S | c + m < p.1}
    nlinarith

/-- USA TST 2011 Problem 8. Let n ≥ 1 and let S be a set of pairs (a, b) of integers with
1 ≤ a < b ≤ 2ⁿ and more than n · 2ⁿ⁺¹ elements. Then there are integers a < b < c < d such that
(a, c), (b, d) and (a, d) are all in S. (All integers here are positive, so ℕ is used.) -/
theorem tst2011_p8 (n : ℕ) (_hn : 1 ≤ n) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 2 ^ n) (hcard : n * 2 ^ (n + 1) < #S) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ (a, c) ∈ S ∧ (b, d) ∈ S ∧ (a, d) ∈ S := by
  by_contra h
  have := triangle n 0 S h fun p hp => by have := hS p hp; omega
  have : n * 2 ^ n ≤ n * 2 ^ (n + 1) :=
    Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by norm_num) (by omega))
  omega

#print axioms tst2011_p8
