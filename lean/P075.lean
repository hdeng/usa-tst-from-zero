import Mathlib

open Finset

/-- USA TST 2016 Problem 5. Let `n ≥ 4`. The functions `W` from pairs of elements of an `n`-element
set (here `Fin n`) to the reals with
`∑_{a ∈ A} ∑_{b ∈ B} ∑_{c ∈ C} W(a,b) W(b,c) = |A| |B| |C|` for every partition of the set into
disjoint sets `A, B, C` (possibly empty) are exactly those with `W(a,b) = 1` for all `a ≠ b` and
those with `W(a,b) = -1` for all `a ≠ b`; the values `W(a,a)` are arbitrary. -/
theorem tst2016_p5 (n : ℕ) (hn : 4 ≤ n) (W : Fin n → Fin n → ℝ) :
    (∀ A B C : Finset (Fin n), Disjoint A B → Disjoint B C → Disjoint A C →
      A ∪ B ∪ C = Finset.univ →
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, W a b * W b c = (A.card : ℝ) * B.card * C.card) ↔
      (∀ a b, a ≠ b → W a b = 1) ∨ (∀ a b, a ≠ b → W a b = -1) := by
  classical
  constructor
  swap
  · intro h A B C h1 h2 h3 _
    have h4 : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, W a b * W b c = 1 := by
      intro a ha b hb c hc
      have hab : a ≠ b := fun e => disjoint_left.1 h1 ha (e ▸ hb)
      have hbc : b ≠ c := fun e => disjoint_left.1 h2 hb (e ▸ hc)
      rcases h with h | h <;> rw [h a b hab, h b c hbc] <;> norm_num
    rw [sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => sum_congr rfl (h4 a ha b hb)))]
    simp; ring
  intro H
  -- the condition when `C` is the set of all remaining elements
  have H' : ∀ A B : Finset (Fin n), Disjoint A B →
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ univ \ (A ∪ B), W a b * W b c
        = (A.card : ℝ) * B.card * (n - A.card - B.card) := by
    intro A B hAB
    have h1 : B ⊆ A ∪ B := subset_union_right
    have h2 : A ⊆ A ∪ B := subset_union_left
    rw [H A B (univ \ (A ∪ B)) hAB (disjoint_sdiff.mono_left h1) (disjoint_sdiff.mono_left h2)
      (by rw [union_sdiff_of_subset (subset_univ _)])]
    have h3 := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
    rw [card_union_of_disjoint hAB, card_univ, Fintype.card_fin] at h3
    have h4 : ((univ \ (A ∪ B)).card : ℝ) = n - A.card - B.card := by
      have : (((univ \ (A ∪ B)).card + (A.card + B.card) : ℕ) : ℝ) = n := by rw [h3]
      push_cast at this; linarith
    rw [h4]
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  -- the mirrored condition when `A` is the set of all remaining elements
  have H'' : ∀ B C : Finset (Fin n), Disjoint B C →
      ∑ a ∈ univ \ (B ∪ C), ∑ b ∈ B, ∑ c ∈ C, W a b * W b c
        = (n - B.card - C.card : ℝ) * B.card * C.card := by
    intro B C hBC
    have h1 : B ⊆ B ∪ C := subset_union_left
    have h2 : C ⊆ B ∪ C := subset_union_right
    rw [H (univ \ (B ∪ C)) B C (disjoint_sdiff.mono_left h1).symm hBC
      (disjoint_sdiff.mono_left h2).symm
      (by rw [union_assoc, sdiff_union_of_subset (subset_univ _)])]
    have h3 := card_sdiff_add_card_eq_card (subset_univ (B ∪ C))
    rw [card_union_of_disjoint hBC, card_univ, Fintype.card_fin] at h3
    have h4 : ((univ \ (B ∪ C)).card : ℝ) = n - B.card - C.card := by
      have : (((univ \ (B ∪ C)).card + (B.card + C.card) : ℕ) : ℝ) = n := by rw [h3]
      push_cast at this; linarith
    rw [h4]
  have sd : ∀ (x y z : Fin n), x ≠ y → x ≠ z → y ≠ z →
      univ \ ({x} ∪ {y}) = insert z (univ \ ({x} ∪ {y, z}) : Finset (Fin n)) ∧
        z ∉ (univ \ ({x} ∪ {y, z}) : Finset (Fin n)) := by
    intro x y z hxy hxz hyz
    constructor
    · ext w
      simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_singleton, mem_insert]
      by_cases h : w = z
      · subst h; simp [hxz.symm, hyz.symm]
      · simp [h]
    · simp
  -- step 2: no weight between different elements is zero
  have hW0 : ∀ a b, a ≠ b → W a b ≠ 0 := by
    intro a b hab h0
    have := H' {a} {b} (disjoint_singleton.2 hab)
    simp only [sum_singleton, h0, zero_mul, sum_const_zero, card_singleton, Nat.cast_one] at this
    linarith
  -- step 3
  have h3 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → W a b * W b c + W a c * W c b = 2 := by
    intro a b c hab hac hbc
    have e1 := H' {a} {b} (disjoint_singleton.2 hab)
    have e2 := H' {a} {c} (disjoint_singleton.2 hac)
    have e3 := H' {a} {b, c} (by simp [hab, hac])
    obtain ⟨s1, s2⟩ := sd a b c hab hac hbc
    obtain ⟨s3, s4⟩ := sd a c b hac hab hbc.symm
    rw [s1] at e1
    rw [s3] at e2
    rw [pair_comm c b] at e2 s4
    simp only [sum_singleton, sum_insert s2, card_singleton, Nat.cast_one] at e1
    simp only [sum_singleton, sum_insert s4, card_singleton, Nat.cast_one] at e2
    rw [sum_singleton, sum_pair hbc, card_pair hbc, card_singleton] at e3
    push_cast at e3
    linarith
  -- step 4
  have h4 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → W b a * W a c + W a b * W b c = 2 := by
    intro a b c hab hac hbc
    have e1 := H'' {a} {c} (disjoint_singleton.2 hac)
    have e2 := H'' {b} {c} (disjoint_singleton.2 hbc)
    have e3 := H'' {a, b} {c} (by simp [hac, hbc, hac.symm, hbc.symm])
    obtain ⟨s1, s2⟩ := sd c a b hac.symm hbc.symm hab
    obtain ⟨s3, s4⟩ := sd c b a hbc.symm hac.symm hab.symm
    rw [union_comm, s1] at e1
    rw [union_comm, s3] at e2
    rw [union_comm] at e3
    rw [pair_comm b a] at e2 s4
    simp only [sum_singleton, sum_insert s2, card_singleton, Nat.cast_one] at e1
    simp only [sum_singleton, sum_insert s4, card_singleton, Nat.cast_one] at e2
    simp only [sum_singleton, sum_pair hab, sum_add_distrib, card_pair hab, card_singleton] at e3
    push_cast at e3
    linarith
  -- steps 5 and 6
  have h5 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → W a b = W b c := by
    intro a b c hab hac hbc
    have r1 := h3 a b c hab hac hbc
    have r2 := h4 a c b hac hab hbc.symm
    have r3 := h3 c a b hac.symm hbc.symm hab
    have e : W a b * W b c = W c a * W a b := by linarith
    have r4 := h3 b c a hbc hab.symm hac.symm
    have r5 := h4 a b c hab hac hbc
    have e2 : W a b * W b c = W b c * W c a := by linarith
    have e3 : W b c = W c a := mul_left_cancel₀ (hW0 a b hab) (by rw [e]; ring)
    have e4 : W a b = W c a := mul_left_cancel₀ (hW0 b c hbc) (by rw [← e2]; ring)
    rw [e4, e3]
  -- two more points
  have hmore : ∀ a b : Fin n, ∃ c d, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d := by
    intro a b
    have h1 : 1 < (univ \ {a, b} : Finset (Fin n)).card := by
      have h2 := card_sdiff_add_card_eq_card (subset_univ ({a, b} : Finset (Fin n)))
      rw [card_univ, Fintype.card_fin] at h2
      have h6 := card_le_two (a := a) (b := b)
      omega
    obtain ⟨c, hc, d, hd, hcd⟩ := one_lt_card.1 h1
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc hd
    exact ⟨c, d, hc.1, hc.2, hd.1, hd.2, hcd⟩
  -- step 7
  have h7 : ∀ a b, a ≠ b → W a b = W b a := by
    intro a b hab
    obtain ⟨c, d, hca, hcb, hda, hdb, hcd⟩ := hmore a b
    rw [h5 a b c hab hca.symm hcb.symm, h5 b c d hcb.symm hdb.symm hcd, h5 c d b hcd hcb hdb,
      h5 d b a hdb hda hab.symm]
  -- step 8
  have h8 : ∀ a b c, a ≠ b → b ≠ c → W a b = W b c := by
    intro a b c hab hbc
    by_cases hac : a = c
    · subst hac; exact h7 a b hab
    · exact h5 a b c hab hac hbc
  have h9 : ∀ a b c d, a ≠ b → c ≠ d → W a b = W c d := by
    intro a b c d hab hcd
    by_cases hbc : b = c
    · subst hbc; exact h8 a b d hab hcd
    · rw [h8 a b c hab hbc, h8 b c d hbc hcd]
  -- step 9
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have hxy : x ≠ y := by simp [x, y]
  obtain ⟨z, -, hzx, hzy, -⟩ := hmore x y
  have h10 := h3 x y z hxy hzx.symm hzy.symm
  rw [h9 y z x y hzy.symm hxy, h9 x z x y hzx.symm hxy, h9 z y x y hzy hxy] at h10
  have h11 : (W x y - 1) * (W x y + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h11 with h | h
  · left; intro a b hab; rw [h9 a b x y hab hxy]; linarith
  · right; intro a b hab; rw [h9 a b x y hab hxy]; linarith

#print axioms tst2016_p5
