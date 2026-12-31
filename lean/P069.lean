import Mathlib

open Finset

/-- USA TST 2015 Problem 5. Fix n ≥ 1. A tournament on n vertices is a relation `R` (`R u v` means
u → v) with exactly one of u → v, v → u for u ≠ v and no loops. A coloring with χ colors gives each
directed edge a color, so that u → v and v → w always have different colors. The minimum possible
χ over all tournaments on n vertices is ⌈log₂ n⌉ (`Nat.clog 2 n`, the least k with n ≤ 2 ^ k). -/
theorem tst2015_p5 (n : ℕ) (_hn : 0 < n) :
    IsLeast {χ : ℕ | ∃ R : Fin n → Fin n → Prop,
      (∀ u, ¬ R u u) ∧ (∀ u v, u ≠ v → (R u v ∧ ¬ R v u) ∨ (R v u ∧ ¬ R u v)) ∧
      ∃ color : ∀ u v, R u v → Fin χ,
        ∀ u v w (h₁ : R u v) (h₂ : R v w), color u v h₁ ≠ color v w h₂} (Nat.clog 2 n) := by
  classical
  constructor
  · -- arrows go from larger to smaller labels, colored by a bit that is 1 at the tail, 0 at the head
    have key : ∀ u v : Fin n, v < u →
        ∃ i : Fin (Nat.clog 2 n), (u : ℕ).testBit i = true ∧ (v : ℕ).testBit i = false := by
      intro u v h
      by_contra hc
      push Not at hc
      have hle : (u : ℕ) ≤ v := by
        have : (u : ℕ) &&& v = u := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_and]
          by_cases hi : i < Nat.clog 2 n
          · cases hu : (u : ℕ).testBit i
            · simp
            · have := hc ⟨i, hi⟩ hu
              simpa using this
          · have : (u : ℕ).testBit i = false := by
              apply Nat.testBit_lt_two_pow
              calc (u : ℕ) < n := u.2
                _ ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
                _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
            simp [this]
        rw [← this]; exact Nat.and_le_right
      exact absurd h (not_lt.mpr hle)
    refine ⟨fun u v => v < u, fun u => lt_irrefl u, fun u v h => ?_,
      fun u v h => (key u v h).choose, fun u v w h₁ h₂ heq => ?_⟩
    · rcases lt_or_gt_of_ne h with h | h
      · exact Or.inr ⟨h, not_lt.mpr h.le⟩
      · exact Or.inl ⟨h, not_lt.mpr h.le⟩
    · have a := (key u v h₁).choose_spec.2
      have b := (key v w h₂).choose_spec.1
      dsimp only at heq
      rw [heq, b] at a
      exact absurd a (by simp)
  · -- label a vertex by the set of colors that leave it: labels differ, so n ≤ 2 ^ χ
    rintro χ ⟨R, -, htour, color, hcol⟩
    let S : Fin n → Finset (Fin χ) := fun u => {c | ∃ v, ∃ h : R u v, color u v h = c}
    have sep : ∀ u v, R u v → S u ≠ S v := by
      intro u v h heq
      have h1 : color u v h ∈ S u := by simp only [S, mem_filter, mem_univ, true_and]; exact ⟨v, h, rfl⟩
      rw [heq] at h1
      simp only [S, mem_filter, mem_univ, true_and] at h1
      obtain ⟨w, h2, h3⟩ := h1
      exact hcol u v w h h2 h3.symm
    have inj : Function.Injective S := by
      intro u v heq
      by_contra hne
      rcases htour u v hne with ⟨h, -⟩ | ⟨h, -⟩
      · exact sep u v h heq
      · exact sep v u h heq.symm
    have hc := Fintype.card_le_of_injective S inj
    rw [Fintype.card_fin, Fintype.card_finset, Fintype.card_fin] at hc
    exact Nat.clog_le_of_le_pow hc

#print axioms tst2015_p5
