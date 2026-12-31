import Mathlib

open Finset

/-- The label of the point p when R is the set of red points: the smallest distance to a blue
point (a point outside R) in the same column (equal x) or in the same row (equal y). -/
noncomputable def label (R : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  sInf {d : ℕ | ∃ q ∉ R, (q.1 = p.1 ∨ q.2 = p.2) ∧ d = (q.1 - p.1).natAbs + (q.2 - p.2).natAbs}

/-- The label is at most the number of red points in the row. -/
lemma label_le_row (R : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : label R p ≤ #{q ∈ R | q.2 = p.2} := by
  have : #((range (label R p)).image fun j : ℕ => ((p.1 + j, p.2) : ℤ × ℤ)) = label R p := by
    rw [card_image_of_injective, card_range]
    intro a b h
    simpa using h
  rw [← this]
  apply card_le_card
  intro q hq
  rw [mem_image] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  rw [mem_range] at hj
  rw [mem_filter]
  refine ⟨?_, rfl⟩
  by_contra hb
  have : label R p ≤ j := Nat.sInf_le ⟨_, hb, Or.inr rfl, by simp⟩
  omega

/-- The label is at most the number of red points in the column. -/
lemma label_le_col (R : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : label R p ≤ #{q ∈ R | q.1 = p.1} := by
  have : #((range (label R p)).image fun j : ℕ => ((p.1, p.2 + j) : ℤ × ℤ)) = label R p := by
    rw [card_image_of_injective, card_range]
    intro a b h
    simpa using h
  rw [← this]
  apply card_le_card
  intro q hq
  rw [mem_image] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  rw [mem_range] at hj
  rw [mem_filter]
  refine ⟨?_, rfl⟩
  by_contra hb
  have : label R p ≤ j := Nat.sInf_le ⟨_, hb, Or.inl rfl, by simp⟩
  omega

lemma upper (R : Finset (ℤ × ℤ)) : ((∑ p ∈ R, label R p : ℕ) : ℝ) ≤ #R * Real.sqrt #R := by
  classical
  have hrow : ∀ y : ℤ, ((∑ p ∈ R with p.2 = y, label R p : ℕ) : ℝ)
      ≤ #{p ∈ R | p.2 = y} * Real.sqrt #R := by
    intro y
    set r := #{p ∈ R | p.2 = y} with hr
    have h1 : ∑ p ∈ R with p.2 = y, label R p ≤ r * r := by
      refine (sum_le_card_nsmul _ _ r fun p hp => ?_).trans (by simp [hr])
      have := label_le_row R p
      rwa [(mem_filter.mp hp).2] at this
    have h2 : ∑ p ∈ R with p.2 = y, label R p ≤ #R := by
      calc ∑ p ∈ R with p.2 = y, label R p
          ≤ ∑ p ∈ R with p.2 = y, #{q ∈ R | q.1 = p.1} := sum_le_sum fun p _ => label_le_col R p
        _ = #(({p ∈ R | p.2 = y}).biUnion fun p => {q ∈ R | q.1 = p.1}) := by
            rw [card_biUnion]
            intro p hp q hq hpq
            rw [Function.onFun, disjoint_left]
            intro s hs hs'
            apply hpq
            exact Prod.ext ((mem_filter.mp hs).2.symm.trans (mem_filter.mp hs').2)
              ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
        _ ≤ #R := card_le_card (biUnion_subset.mpr fun p _ => filter_subset _ _)
    generalize ∑ p ∈ R with p.2 = y, label R p = L at h1 h2 ⊢
    have h1' : (L : ℝ) ≤ r * r := by exact_mod_cast h1
    have h2' : (L : ℝ) ≤ #R := by exact_mod_cast h2
    have s0 := Real.sqrt_nonneg (#R : ℝ)
    have s1 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) #R)
    have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hsq : (L : ℝ) * L ≤ (r * Real.sqrt #R) * (r * Real.sqrt #R) := by
      calc (L : ℝ) * L ≤ (r * r) * #R := mul_le_mul h1' h2' L0 (by positivity)
        _ = _ := by linear_combination -(r : ℝ) * r * s1
    exact (mul_self_le_mul_self_iff L0 (by positivity)).mpr hsq
  have e1 : ∑ p ∈ R, label R p = ∑ y ∈ R.image Prod.snd, ∑ p ∈ R with p.2 = y, label R p :=
    (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem _ hp) _).symm
  have e2 : #R = ∑ y ∈ R.image Prod.snd, #{p ∈ R | p.2 = y} :=
    card_eq_sum_card_fiberwise fun p hp => mem_coe.mpr (mem_image_of_mem _ hp)
  rw [e1]
  push_cast
  calc ∑ y ∈ R.image Prod.snd, ∑ p ∈ R with p.2 = y, (label R p : ℝ)
      ≤ ∑ y ∈ R.image Prod.snd, (#{p ∈ R | p.2 = y} : ℝ) * Real.sqrt #R :=
        sum_le_sum fun y _ => by have := hrow y; push_cast at this; exact this
    _ = #R * Real.sqrt #R := by
        rw [← sum_mul]; congr 1; conv_rhs => rw [e2]
        push_cast; rfl

/-- In a full 4s × 4s square the 4s² points at depth at least s have label at least s. -/
lemma square (s : ℕ) (hs : 0 < s) : ∃ R : Finset (ℤ × ℤ), #R = 16 * s ^ 2 ∧
    4 * s ^ 3 ≤ ∑ p ∈ R, label R p := by
  refine ⟨Ico 0 (4 * (s : ℤ)) ×ˢ Ico 0 (4 * (s : ℤ)), ?_, ?_⟩
  · rw [card_product, Int.card_Ico]
    have : (4 * (s : ℤ) - 0).toNat = 4 * s := by omega
    rw [this]; ring
  · set R := Ico 0 (4 * (s : ℤ)) ×ˢ Ico 0 (4 * (s : ℤ)) with hR
    have hsub : Ico (s : ℤ) (3 * s) ×ˢ Ico (s : ℤ) (3 * s) ⊆ R := by
      intro p hp
      simp only [hR, mem_product, mem_Ico] at hp ⊢
      omega
    have hc : #(Ico (s : ℤ) (3 * s) ×ˢ Ico (s : ℤ) (3 * s)) = 4 * s ^ 2 := by
      rw [card_product, Int.card_Ico]
      have : (3 * (s : ℤ) - s).toNat = 2 * s := by omega
      rw [this]; ring
    calc 4 * s ^ 3 = #(Ico (s : ℤ) (3 * s) ×ˢ Ico (s : ℤ) (3 * s)) • s := by
          rw [hc, smul_eq_mul]; ring
      _ ≤ ∑ p ∈ Ico (s : ℤ) (3 * s) ×ˢ Ico (s : ℤ) (3 * s), label R p := by
          apply card_nsmul_le_sum
          intro p hp
          simp only [mem_product, mem_Ico] at hp
          apply le_csInf
          · exact ⟨_, (p.1, -1), by simp [hR], Or.inl rfl, rfl⟩
          · rintro d ⟨q, hq, h, rfl⟩
            simp only [hR, mem_product, mem_Ico] at hq
            omega
      _ ≤ _ := sum_le_sum_of_subset hsub

/-- USA TST 2026 Problem 4. The points of ℤ² in the finite set R are red (n = |R| of them, n ≥ 1),
all others are blue. Each red point gets the distance to the nearest blue point in its row or
column (`label`). The smallest real α such that the sum of the labels is at most 100 · n^α for
every n and every choice of the red points is 3/2. -/
theorem tst2026_p4 :
    IsLeast {α : ℝ | ∀ n : ℕ, 0 < n → ∀ R : Finset (ℤ × ℤ), #R = n →
      ((∑ p ∈ R, label R p : ℕ) : ℝ) ≤ 100 * (n : ℝ) ^ α} (3 / 2) := by
  constructor
  · rintro n hn R rfl
    have hpos : (0 : ℝ) < #R := by exact_mod_cast hn
    have e : (#R : ℝ) ^ (3 / 2 : ℝ) = #R * Real.sqrt #R := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [e]
    have := upper R
    have : 0 ≤ (#R : ℝ) * Real.sqrt #R := by positivity
    linarith
  · intro α hα
    by_contra hlt
    push Not at hlt
    have hpos : 0 < 3 - 2 * α := by linarith
    have ht := (tendsto_rpow_atTop hpos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨s, hs0, hs⟩ := ((Filter.eventually_gt_atTop 0).and
      (ht.eventually_gt_atTop (25 * (16 : ℝ) ^ α))).exists
    obtain ⟨R, hR, hsum⟩ := square s hs0
    have h1 := hα (16 * s ^ 2) (by positivity) R hR
    have h2 : (4 * (s : ℝ) ^ 3) ≤ ((∑ p ∈ R, label R p : ℕ) : ℝ) := by exact_mod_cast hsum
    have sp : (0 : ℝ) < s := by exact_mod_cast hs0
    have h3 : (((16 * s ^ 2 : ℕ)) : ℝ) ^ α = 16 ^ α * (s : ℝ) ^ (2 * α) := by
      push_cast
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul sp.le]
      norm_num
    have h4 : (s : ℝ) ^ 3 = (s : ℝ) ^ (3 - 2 * α) * (s : ℝ) ^ (2 * α) := by
      rw [← Real.rpow_add sp, ← Real.rpow_natCast]; congr 1; push_cast; ring
    have h5 : 0 < (s : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos sp _
    simp only [Function.comp] at hs
    rw [h3] at h1
    have h6 := mul_lt_mul_of_pos_right hs h5
    rw [← h4] at h6
    linarith

#print axioms tst2026_p4
