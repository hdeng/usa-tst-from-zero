import Mathlib

open Finset

/-- Step 11. -/
lemma nudge (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (c h : ℤ) (hh : (p : ℤ) ^ 2 ∣ h) :
    (p : ℤ) ^ 5 ∣ (c + h) ^ p - c ^ p - p * c ^ (p - 1) * h := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h1 : (c + h) ^ p - c ^ p - p * c ^ (p - 1) * h
      = ∑ m ∈ range (p - 1), c ^ m * h ^ (p - m) * (p.choose m : ℤ) := by
    rw [add_pow, sum_range_succ, hq, sum_range_succ, Nat.add_sub_cancel, Nat.choose_self, Nat.sub_self,
      show q + 1 - q = 1 by omega, Nat.choose_symm_of_eq_add (show q + 1 = q + 1 by rfl), Nat.choose_one_right]
    push_cast; ring
  rw [h1]
  apply dvd_sum
  intro m hm
  have hm := mem_range.1 hm
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · apply Dvd.dvd.mul_right
    apply Dvd.dvd.mul_left
    calc (p : ℤ) ^ 5 ∣ ((p : ℤ) ^ 2) ^ 3 := by rw [← pow_mul]; exact pow_dvd_pow _ (by norm_num)
      _ ∣ h ^ 3 := pow_dvd_pow_of_dvd hh 3
      _ ∣ h ^ (p - 0) := pow_dvd_pow _ (by omega)
  · have h2 : (p : ℤ) ∣ (p.choose m : ℤ) := by
      exact_mod_cast hp.dvd_choose_self hm0.ne' (by omega)
    have h3 : (p : ℤ) ^ 4 ∣ h ^ (p - m) :=
      calc (p : ℤ) ^ 4 = ((p : ℤ) ^ 2) ^ 2 := by ring
        _ ∣ h ^ 2 := pow_dvd_pow_of_dvd hh 2
        _ ∣ h ^ (p - m) := pow_dvd_pow _ (by omega)
    rw [show (p : ℤ) ^ 5 = p ^ 4 * p by ring]
    exact mul_dvd_mul (h3.mul_left _) h2

/-- Part A: primes beyond `N` with a cube root of unity `W` modulo `p^5`. -/
lemma partA (N : ℕ) : ∃ p : ℕ, p.Prime ∧ N < p ∧ 3 < p ∧ 3 ∣ p - 1 ∧ ∃ W : ℤ,
    (p : ℤ) ^ 5 ∣ W ^ 3 - 1 ∧ (p : ℤ) ^ 5 ∣ W ^ 2 + W + 1 ∧ ¬ (p : ℤ) ∣ W ∧ ¬ (p : ℤ) ∣ W - 1 ∧
      ¬ (p : ℤ) ∣ W + 1 := by
  set m := (N + 3).factorial with hm
  have hm0 : 0 < m := Nat.factorial_pos _
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := m ^ 2 + m + 1) (by nlinarith)
  haveI : Fact p.Prime := ⟨hp⟩
  have hNp : N + 3 < p := by
    by_contra h
    have h1 : p ∣ m := Nat.dvd_factorial hp.pos (not_lt.1 h)
    have h2 : p ∣ m ^ 2 + m := by
      rw [pow_two]; exact dvd_add (h1.mul_left m) h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h2).1 hpd))
  have hdZ : (p : ℤ) ∣ (m : ℤ) ^ 2 + m + 1 := by exact_mod_cast hpd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have small : ∀ n : ℤ, 0 < n → n ≤ 3 → ¬ (p : ℤ) ∣ n := by
    intro n h0 h3 hd
    have := Int.le_of_dvd h0 hd
    omega
  have hm1 : ¬ (p : ℤ) ∣ (m : ℤ) - 1 := by
    intro h
    apply small 3 (by norm_num) le_rfl
    have := dvd_sub hdZ (h.mul_right ((m : ℤ) + 2))
    ring_nf at this; exact this
  have hmp : ¬ (p : ℤ) ∣ (m : ℤ) := by
    intro h
    apply small 1 (by norm_num) (by norm_num)
    have := dvd_sub hdZ (h.mul_right ((m : ℤ) + 1))
    ring_nf at this; exact this
  have hm1' : ¬ (p : ℤ) ∣ (m : ℤ) + 1 := by
    intro h
    apply small 1 (by norm_num) (by norm_num)
    have := dvd_sub hdZ (h.mul_right (m : ℤ))
    ring_nf at this; exact this
  have hm3 : (p : ℤ) ∣ (m : ℤ) ^ 3 - 1 := by
    have := hdZ.mul_left ((m : ℤ) - 1)
    ring_nf at this ⊢; exact this
  -- step 2
  have h3 : 3 ∣ p - 1 := by
    have ho : orderOf (m : ZMod p) = 3 := by
      haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      apply orderOf_eq_prime
      · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hm3
        push_cast at this; exact sub_eq_zero.1 this
      · intro h
        apply hm1
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h, sub_self]
    rw [← ho]
    apply orderOf_dvd_of_pow_eq_one
    apply ZMod.pow_card_sub_one_eq_one
    intro h
    apply hmp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact h
  -- steps 3 and 4
  have hW : (p : ℤ) ∣ (m : ℤ) ^ p ^ 4 - m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [ZMod.pow_card_pow, sub_self]
  have trans : ∀ t : ℤ, ¬ (p : ℤ) ∣ (m : ℤ) + t → ¬ (p : ℤ) ∣ (m : ℤ) ^ p ^ 4 + t := by
    intro t ht h
    apply ht
    have := dvd_sub h hW
    ring_nf at this ⊢; exact this
  have hW3 : (p : ℤ) ^ 5 ∣ ((m : ℤ) ^ p ^ 4) ^ 3 - 1 := by
    have := dvd_sub_pow_of_dvd_sub hm3 4
    rw [one_pow, ← pow_mul, mul_comm 3, pow_mul] at this
    exact this
  have hW1 : ¬ (p : ℤ) ∣ (m : ℤ) ^ p ^ 4 - 1 := by
    rw [sub_eq_add_neg] at hm1 ⊢
    exact trans (-1) hm1
  refine ⟨p, hp, by omega, by omega, h3, (m : ℤ) ^ p ^ 4, hW3, ?_, ?_, hW1, trans 1 hm1'⟩
  · apply hpZ.pow_dvd_of_dvd_mul_left 5 hW1
    convert hW3 using 1; ring
  · have := trans 0 (by simpa using hmp)
    simpa using this

/-- Part B: `a` and `b` below `p`, one of them `W` times the other modulo `p^2`. -/
lemma partB (p : ℕ) (hp : p.Prime) (W : ℤ) (h1 : (p : ℤ) ^ 5 ∣ W ^ 2 + W + 1)
    (h2 : ¬ (p : ℤ) ∣ W) (h3 : ¬ (p : ℤ) ∣ W - 1) (h4 : ¬ (p : ℤ) ∣ W + 1) :
    ∃ x y : ℤ, 0 < x ∧ x < p ∧ 0 < y ∧ y < p ∧ (p : ℤ) ^ 2 ∣ y - x * W := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hq : (p : ℤ) ^ 2 ∣ W ^ 2 + W + 1 := (pow_dvd_pow _ (by norm_num)).trans h1
  haveI : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  -- step 5
  have hc : (univ : Finset (ZMod (p ^ 2))).card < (range (p + 1) ×ˢ range (p + 1)).card := by
    rw [card_univ, ZMod.card, card_product, card_range]; nlinarith
  obtain ⟨⟨x, y⟩, hxy, ⟨x', y'⟩, hxy', hne, hf⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun q : ℕ × ℕ => (((q.1 : ℤ) - W * q.2 : ℤ) : ZMod (p ^ 2))) (fun _ _ => by simp)
  simp only [mem_product, mem_range] at hxy hxy'
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hf
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (x' : ℤ) - x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = (y' : ℤ) - y := ⟨_, rfl⟩
  have hXY : (p : ℤ) ^ 2 ∣ X - W * Y := by
    push_cast at hf; rw [hX, hY]; convert hf using 1; ring
  have hX1 : |X| ≤ p := by rw [abs_le]; omega
  have hY1 : |Y| ≤ p := by rw [abs_le]; omega
  have h0 : ¬ (X = 0 ∧ Y = 0) := by
    rintro ⟨h5, h6⟩
    apply hne
    rw [Prod.mk.injEq]; omega
  have hXYp : (p : ℤ) ∣ X - W * Y := (dvd_pow_self _ (by norm_num)).trans hXY
  -- step 7
  have hsum : X + Y = 0 → (p : ℤ) ∣ Y := by
    intro h5
    have h6 : (p : ℤ) ∣ (W + 1) * Y := by
      have := (dvd_neg.2 hXYp)
      convert this using 1; linear_combination h5
    exact (hpZ.dvd_or_dvd h6).resolve_left h4
  have hY0 : ¬ (p : ℤ) ∣ Y := by
    intro h5
    have h6 : (p : ℤ) ∣ X := by
      have := dvd_add hXYp (h5.mul_left W)
      convert this using 1; ring
    obtain ⟨u, hu⟩ := h6
    obtain ⟨v, hv⟩ := h5
    have hu1 : |u| ≤ 1 := by
      rw [hu, abs_mul, abs_of_pos hp0] at hX1; nlinarith
    have hv1 : |v| ≤ 1 := by
      rw [hv, abs_mul, abs_of_pos hp0] at hY1; nlinarith
    have huv : (p : ℤ) ∣ u - W * v := by
      rw [hu, hv, pow_two] at hXY
      apply Int.dvd_of_mul_dvd_mul_left hp0.ne'
      convert hXY using 1; ring
    rw [abs_le] at hu1 hv1
    obtain ⟨hu2, hu3⟩ := hu1
    obtain ⟨hv2, hv3⟩ := hv1
    have hp1 : ¬ (p : ℤ) ∣ 1 := hpZ.not_dvd_one
    have neg : ∀ t : ℤ, (p : ℤ) ∣ -t → (p : ℤ) ∣ t := fun t => (dvd_neg).1
    interval_cases u <;> interval_cases v
    · exact h3 (by convert huv using 1; ring)
    · exact hp1 (neg _ (by simpa using huv))
    · exact h4 (neg _ (by convert huv using 1; ring))
    · exact h2 (by convert huv using 1; ring)
    · exact h0 ⟨by simpa using hu, by simpa using hv⟩
    · exact h2 (neg _ (by convert huv using 1; ring))
    · exact h4 (by convert huv using 1; ring)
    · exact hp1 (by simpa using huv)
    · exact h3 (neg _ (by convert huv using 1; ring))
  have hX0 : ¬ (p : ℤ) ∣ X := by
    intro h5
    have h6 : (p : ℤ) ∣ W * Y := by
      have := dvd_sub h5 hXYp
      convert this using 1; ring
    exact (hpZ.dvd_or_dvd h6).elim h2 hY0
  have hXne : X ≠ 0 := fun h => hX0 (h ▸ dvd_zero _)
  have hYne : Y ≠ 0 := fun h => hY0 (h ▸ dvd_zero _)
  have hXp : |X| < p := lt_of_le_of_ne hX1 (fun h => hX0 ((dvd_abs _ _).1 (h ▸ dvd_rfl)))
  have hYp : |Y| < p := lt_of_le_of_ne hY1 (fun h => hY0 ((dvd_abs _ _).1 (h ▸ dvd_rfl)))
  have hS : X + Y ≠ 0 := fun h => hY0 (hsum h)
  rw [abs_lt] at hXp hYp
  -- step 8; the relation with `W` is kept in every case
  have key : ∀ X Y : ℤ, 0 < Y → X ≠ 0 → X + Y ≠ 0 → -(p : ℤ) < X → X < p → Y < p →
      (p : ℤ) ^ 2 ∣ X - W * Y → ∃ x y : ℤ, 0 < x ∧ x < p ∧ 0 < y ∧ y < p ∧ (p : ℤ) ^ 2 ∣ y - x * W := by
    intro X Y hY hXne hS hX1 hX2 hY2 hd
    rcases lt_or_gt_of_ne hXne with h5 | h5
    · rcases lt_or_gt_of_ne hS with h6 | h6
      · refine ⟨-X - Y, Y, by omega, by omega, hY, hY2, ?_⟩
        have := dvd_add (hd.mul_right W) (hq.mul_right Y)
        convert this using 1; ring
      · refine ⟨-X, X + Y, by omega, by omega, h6, by omega, ?_⟩
        have := dvd_add (hd.mul_right (1 + W)) (hq.mul_right Y)
        convert this using 1; ring
    · exact ⟨Y, X, hY, hY2, h5, hX2, by convert hd using 1; ring⟩
  rcases lt_or_gt_of_ne hYne with h5 | h5
  · exact key (-X) (-Y) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have := dvd_neg.2 hXY; convert this using 1; ring)
  · exact key X Y h5 hXne hS (by omega) (by omega) (by omega) hXY

/-- Part C. -/
lemma partC (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (h3 : 3 ∣ p - 1) (W : ℤ)
    (hW3 : (p : ℤ) ^ 5 ∣ W ^ 3 - 1) (hW : (p : ℤ) ^ 5 ∣ W ^ 2 + W + 1) (a b : ℤ)
    (hab : (p : ℤ) ^ 2 ∣ b - a * W) : (p : ℤ) ^ 5 ∣ (a + b) ^ p - a ^ p - b ^ p := by
  obtain ⟨h, hh⟩ : ∃ h, h = b - a * W := ⟨_, rfl⟩
  rw [← hh] at hab
  have n1 := nudge p hp hp3.le (a * W) h hab
  have n2 := nudge p hp hp3.le (a * (1 + W)) h hab
  rw [show a * W + h = b by rw [hh]; ring] at n1
  rw [show a * (1 + W) + h = a + b by rw [hh]; ring] at n2
  have cast : ∀ z : ℤ, (p : ℤ) ^ 5 ∣ z ↔ (z : ZMod (p ^ 5)) = 0 := by
    intro z; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
  rw [cast] at *
  push_cast at *
  generalize (W : ZMod (p ^ 5)) = w at *
  generalize (a : ZMod (p ^ 5)) = a' at *
  generalize (b : ZMod (p ^ 5)) = b' at *
  generalize (h : ZMod (p ^ 5)) = h' at *
  generalize (p : ZMod (p ^ 5)) = p' at *
  obtain ⟨q, hq⟩ := h3
  have hw3 : w ^ 3 = 1 := sub_eq_zero.1 hW3
  have hwq : w ^ (p - 1) = 1 := by rw [hq, pow_mul, hw3, one_pow]
  have hwp : w ^ p = w := by
    have : w ^ p = w ^ (p - 1) * w := by rw [← pow_succ]; congr 1; omega
    rw [this, hwq, one_mul]
  have heven : Even (p - 1) := hp.even_sub_one (by omega)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have e1 : (1 + w) = -(w ^ 2) := by linear_combination hW
  rw [mul_pow, mul_pow, hwp, hwq] at n1
  rw [e1, mul_pow, mul_pow, heven.neg_pow, hodd.neg_pow, ← pow_mul, ← pow_mul, mul_comm 2, mul_comm 2, pow_mul,
    pow_mul, hwp, hwq] at n2
  linear_combination n2 - n1 - a' ^ p * hW

/-- For every `N` there is a triple with `p > N`. -/
lemma triples (N : ℕ) : ∃ (a b : ℤ) (p : ℕ), N < p ∧ p.Prime ∧ 0 < a ∧ a ≤ b ∧ b < p ∧
    (p : ℤ) ^ 5 ∣ (a + b) ^ p - a ^ p - b ^ p := by
  obtain ⟨p, hp, hN, hp3, h3, W, hW3, hW, g1, g2, g3⟩ := partA N
  obtain ⟨x, y, hx, hxp, hy, hyp, hxy⟩ := partB p hp W hW g1 g2 g3
  have h := partC p hp hp3 h3 W hW3 hW x y hxy
  rcases le_total x y with h1 | h1
  · exact ⟨x, y, p, hN, hp, hx, h1, hyp, h⟩
  · exact ⟨y, x, p, hN, hp, hy, h1, hxp, by convert h using 1; ring⟩

/-- USA TST 2017 Problem 6. There are infinitely many triples `(a, b, p)` with `p` prime and
`0 < a ≤ b < p` such that `p ^ 3` divides `(a + b) ^ p - a ^ p - b ^ p` (a weaker
form). The second part is the original statement, with `p ^ 5`. -/
theorem tst2017_p6 :
    {t : ℤ × ℤ × ℕ | t.2.2.Prime ∧ 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧
      (t.2.2 : ℤ) ^ 3 ∣ (t.1 + t.2.1) ^ t.2.2 - t.1 ^ t.2.2 - t.2.1 ^ t.2.2}.Infinite ∧
    {t : ℤ × ℤ × ℕ | t.2.2.Prime ∧ 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧
      (t.2.2 : ℤ) ^ 5 ∣ (t.1 + t.2.1) ^ t.2.2 - t.1 ^ t.2.2 - t.2.1 ^ t.2.2}.Infinite := by
  have h5 : {t : ℤ × ℤ × ℕ | t.2.2.Prime ∧ 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧
      (t.2.2 : ℤ) ^ 5 ∣ (t.1 + t.2.1) ^ t.2.2 - t.1 ^ t.2.2 - t.2.1 ^ t.2.2}.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨a, b, p, hN, hp, h1, h2, h3, h4⟩ := triples B.2.2
    have : (a, b, p) ≤ B := hB ⟨hp, h1, h2, h3, h4⟩
    exact absurd this.2.2 (not_le.2 hN)
  refine ⟨h5.mono ?_, h5⟩
  rintro t ⟨h1, h2, h3, h4, h6⟩
  exact ⟨h1, h2, h3, h4, (pow_dvd_pow _ (by norm_num)).trans h6⟩

#print axioms tst2017_p6
