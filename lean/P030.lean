import Mathlib

open Finset

/-- USA TST 2010 Problem 6. Let T be a finite set of integers greater than 1. A subset S of T is
good if every t in T shares a factor greater than 1 with some s in S. The number of good subsets
of T is odd. -/
theorem tst2010_p6 (T : Finset ℕ) (hT : ∀ t ∈ T, 1 < t) :
    Odd (#{S ∈ T.powerset | ∀ t ∈ T, ∃ s ∈ S, 1 < Nat.gcd s t}) := by
  classical
  -- the elements of T that A leaves uncovered
  let U : Finset ℕ → Finset ℕ := fun A => {t ∈ T | ∀ s ∈ A, ¬ 1 < Nat.gcd s t}
  let P : Finset (Finset ℕ × Finset ℕ) :=
    {p ∈ T.powerset ×ˢ T.powerset | ∀ a ∈ p.1, ∀ b ∈ p.2, ¬ 1 < Nat.gcd a b}
  -- swapping the two sets pairs up everything except (∅, ∅)
  have h1 : (∑ p ∈ P, (1 : ZMod 2)) = 1 := by
    have h0 : (∅, ∅) ∈ P := by simp [P]
    rw [← add_sum_erase _ _ h0]
    have : ∑ p ∈ P.erase (∅, ∅), (1 : ZMod 2) = 0 := by
      apply sum_involution (fun p _ => (p.2, p.1))
      · intro p _; decide
      · rintro ⟨A, B⟩ hp _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, -⟩ := heq
        rw [mem_erase] at hp
        obtain ⟨hne, hp⟩ := hp
        simp only [P, mem_filter, mem_product, mem_powerset] at hp
        apply hne
        have : B = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro b hb
          have := hp.2 b hb b hb
          rw [Nat.gcd_self] at this
          exact this (hT b (hp.1.1 hb))
        rw [this]
      · rintro ⟨A, B⟩ hp
        simp only [P, mem_erase, mem_filter, mem_product, mem_powerset, ne_eq, Prod.mk.injEq]
          at hp ⊢
        refine ⟨fun h => hp.1 ⟨h.2, h.1⟩, ⟨hp.2.1.2, hp.2.1.1⟩, fun a ha b hb => ?_⟩
        rw [Nat.gcd_comm]
        exact hp.2.2 b hb a ha
      · intro p _; rfl
    rw [this, add_zero]
  -- for fixed A the partners B are exactly the subsets of the uncovered set
  have h2 : (∑ p ∈ P, (1 : ZMod 2)) = ∑ A ∈ T.powerset, (2 : ZMod 2) ^ #(U A) := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun A _ => ?_
    rw [← sum_filter]
    have : {B ∈ T.powerset | ∀ a ∈ A, ∀ b ∈ B, ¬ 1 < Nat.gcd a b} = (U A).powerset := by
      ext B
      simp only [U, mem_filter, mem_powerset, subset_iff]
      constructor
      · intro h b hb
        exact ⟨h.1 hb, fun a ha => h.2 a ha b hb⟩
      · intro h
        exact ⟨fun b hb => (h hb).1, fun a ha b hb => (h hb).2 a ha⟩
    have hc := congrArg card this
    rw [card_powerset] at hc
    rw [sum_const, nsmul_eq_mul, mul_one]
    have hq : (((2 ^ #(U A) : ℕ)) : ZMod 2) = (2 : ZMod 2) ^ #(U A) := by push_cast; rfl
    rw [← hq, ← hc]
    congr!
  have h3 : ∀ A, (2 : ZMod 2) ^ #(U A) =
      if ∀ t ∈ T, ∃ s ∈ A, 1 < Nat.gcd s t then 1 else 0 := by
    intro A
    split_ifs with h
    · have : U A = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro t ht
        simp only [U, mem_filter] at ht
        obtain ⟨s, hs, hst⟩ := h t ht.1
        exact ht.2 s hs hst
      simp [this]
    · push Not at h
      obtain ⟨t, ht, hh⟩ := h
      have : t ∈ U A := by
        simp only [U, mem_filter]
        exact ⟨ht, fun s hs => not_lt.mpr (hh s hs)⟩
      have hz : (2 : ZMod 2) = 0 := by decide
      rw [hz, zero_pow (card_pos.mpr ⟨t, this⟩).ne']
  rw [h2] at h1
  simp only [h3] at h1
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h1
  exact (ZMod.natCast_eq_one_iff_odd).mp h1

#print axioms tst2010_p6
