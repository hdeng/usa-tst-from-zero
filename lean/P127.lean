import Mathlib

open Finset

/-- `n` is chaotic: `n = a^3 + b^3 + a b c` with positive integers `a ≥ b ≥ c`. -/
def Chaotic (n : ℕ) : Prop := ∃ a b c : ℕ, 0 < c ∧ c ≤ b ∧ b ≤ a ∧ n = a ^ 3 + b ^ 3 + a * b * c

/-- The number of triples of a ring where the form vanishes. -/
noncomputable def G (R : Type) [CommRing R] : ℕ :=
  Nat.card {t : R × R × R // t.1 ^ 3 + t.2.1 ^ 3 + t.1 * t.2.1 * t.2.2 = 0}

/-- Step 2 (only the upper bound is needed). -/
lemma G_prime (p : ℕ) (hp : p.Prime) : G (ZMod p) ≤ p ^ 2 - p + 1 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 : G (ZMod p) = ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      if a ^ 3 + b ^ 3 + a * b * c = 0 then 1 else 0 := by
    rw [G, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
    apply sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]
  have h1 : ∀ a b : ZMod p, ∑ c : ZMod p, (if a ^ 3 + b ^ 3 + a * b * c = 0 then 1 else 0)
      ≤ p * ((if a = 0 then 1 else 0) * (if b = 0 then 1 else 0))
        + (if a = 0 then 0 else 1) * (if b = 0 then 0 else 1) := by
    intro a b
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simp [ha, hb, ZMod.card]
    · simp [ha, hb]
    · simp [ha, hb]
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      have h2 : ∀ c : ZMod p, a ^ 3 + b ^ 3 + a * b * c = 0 ↔ c = -(a ^ 3 + b ^ 3) / (a * b) := by
        intro c
        rw [eq_div_iff hab]
        constructor <;> intro h <;> linear_combination h
      simp [h2, ha, hb]
  have h3 : ∑ a : ZMod p, (if a = 0 then 1 else 0) = 1 := by simp
  have h4 : ∑ a : ZMod p, (if a = 0 then 0 else 1) = p - 1 := by
    have h5 : ∑ a : ZMod p, ((if a = 0 then 1 else 0) + (if a = 0 then 0 else 1)) = p := by
      rw [sum_congr rfl (g := fun _ => 1) (fun a _ => by split_ifs <;> rfl)]
      simp [ZMod.card]
    rw [sum_add_distrib, h3] at h5
    omega
  rw [h0]
  calc _ ≤ ∑ a : ZMod p, ∑ b : ZMod p, (p * ((if a = 0 then 1 else 0) * (if b = 0 then 1 else 0))
        + (if a = 0 then 0 else 1) * (if b = 0 then 0 else 1)) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => h1 a b
    _ = p * ((∑ a : ZMod p, (if a = 0 then 1 else 0)) * (∑ a : ZMod p, (if a = 0 then 1 else 0)))
        + (∑ a : ZMod p, (if a = 0 then 0 else 1)) * (∑ a : ZMod p, (if a = 0 then 0 else 1)) := by
        rw [sum_mul_sum, sum_mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl; intro a _
        rw [sum_add_distrib, mul_sum]
    _ = p ^ 2 - p + 1 := by
        rw [h3, h4]
        obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
        rw [hq, Nat.add_sub_cancel]
        have : (q + 1) ^ 2 = q * q + q + (q + 1) := by ring
        rw [this]; omega

/-- Step 3: the Chinese remainder theorem. -/
lemma G_mul (m n : ℕ) (h : m.Coprime n) : G (ZMod (m * n)) = G (ZMod m) * G (ZMod n) := by
  rw [G, G, G, ← Nat.card_prod]
  let e := ZMod.chineseRemainder h
  have he : ∀ a b c : ZMod (m * n), a ^ 3 + b ^ 3 + a * b * c = 0 ↔
      ((e a).1 ^ 3 + (e b).1 ^ 3 + (e a).1 * (e b).1 * (e c).1 = 0) ∧
      ((e a).2 ^ 3 + (e b).2 ^ 3 + (e a).2 * (e b).2 * (e c).2 = 0) := by
    intro a b c
    rw [← map_eq_zero_iff e e.injective, Prod.ext_iff]
    simp
  apply Nat.card_congr
  refine ⟨fun t => (⟨((e t.1.1).1, (e t.1.2.1).1, (e t.1.2.2).1), ((he _ _ _).1 t.2).1⟩,
      ⟨((e t.1.1).2, (e t.1.2.1).2, (e t.1.2.2).2), ((he _ _ _).1 t.2).2⟩),
    fun s => ⟨(e.symm (s.1.1.1, s.2.1.1), e.symm (s.1.1.2.1, s.2.1.2.1), e.symm (s.1.1.2.2, s.2.1.2.2)), ?_⟩, ?_, ?_⟩
  · rw [he]; simp only [RingEquiv.apply_symm_apply]; exact ⟨s.1.2, s.2.2⟩
  · rintro ⟨⟨a, b, c⟩, ht⟩; simp
  · rintro ⟨⟨⟨a, b, c⟩, h1⟩, ⟨⟨a', b', c'⟩, h2⟩⟩; simp

lemma G_prod (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    G (ZMod (∏ p ∈ Q, p)) ≤ ∏ p ∈ Q, (p ^ 2 - p + 1) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty, G]
    haveI : Subsingleton (ZMod 1) := inferInstance
    exact Finite.card_le_one_iff_subsingleton.2 inferInstance
  | insert q Q hq ih =>
    rw [prod_insert hq, prod_insert hq, G_mul]
    · exact Nat.mul_le_mul (G_prime q (hQ q (mem_insert_self _ _))) (ih fun p hp => hQ p (mem_insert_of_mem hp))
    · apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes (hQ q (mem_insert_self _ _)) (hQ p (mem_insert_of_mem hp))).2
        (fun h => hq (h ▸ hp))

/-- In `1, ..., P M` each residue modulo `P` occurs (at most) `M` times. -/
lemma residue_count (P M : ℕ) (hP : 0 < P) (r : ZMod P) :
    ((Icc 1 (P * M)).filter fun x : ℕ => (x : ZMod P) = r).card ≤ M := by
  haveI : NeZero P := ⟨hP.ne'⟩
  have h : ((Icc 1 (P * M)).filter fun x : ℕ => (x : ZMod P) = r).card ≤ (range M).card := by
    apply card_le_card_of_injOn (fun x => (x - 1) / P)
    · intro x hx
      have hx := mem_Icc.1 (mem_filter.1 (mem_coe.1 hx)).1
      apply mem_coe.2
      rw [mem_range, Nat.div_lt_iff_lt_mul hP, mul_comm]; omega
    · intro x hx y hy hxy
      have hx1 := mem_Icc.1 (mem_filter.1 (mem_coe.1 hx)).1
      have hy1 := mem_Icc.1 (mem_filter.1 (mem_coe.1 hy)).1
      have h1 := (mem_filter.1 (mem_coe.1 hx)).2.trans (mem_filter.1 (mem_coe.1 hy)).2.symm
      rw [ZMod.natCast_eq_natCast_iff] at h1
      obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      have h2 : x % P = y % P := Nat.ModEq.add_right_cancel' 1 h1
      simp only [Nat.add_sub_cancel] at hxy
      rw [← Nat.div_add_mod x P, ← Nat.div_add_mod y P, hxy, h2]
  rwa [card_range] at h

/-- Step 4: triples with entries up to `P M` whose value is a multiple of `P`. -/
lemma triple_count (P M : ℕ) (hP : 0 < P) :
    ((Icc 1 (P * M) ×ˢ Icc 1 (P * M) ×ˢ Icc 1 (P * M)).filter
      fun t : ℕ × ℕ × ℕ => P ∣ t.1 ^ 3 + t.2.1 ^ 3 + t.1 * t.2.1 * t.2.2).card ≤ M ^ 3 * G (ZMod P) := by
  classical
  haveI : NeZero P := ⟨hP.ne'⟩
  have hG : G (ZMod P) = (univ.filter fun t : ZMod P × ZMod P × ZMod P =>
      t.1 ^ 3 + t.2.1 ^ 3 + t.1 * t.2.1 * t.2.2 = 0).card := by
    rw [G, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hG]
  apply card_le_mul_card_image_of_maps_to
    (f := fun t : ℕ × ℕ × ℕ => ((t.1 : ZMod P), (t.2.1 : ZMod P), (t.2.2 : ZMod P)))
  · intro t ht
    have h1 := (mem_filter.1 ht).2
    simp only [mem_filter, mem_univ, true_and]
    rw [← ZMod.natCast_eq_zero_iff] at h1
    push_cast at h1; exact h1
  · intro r _
    calc _ ≤ (((Icc 1 (P * M)).filter fun x : ℕ => (x : ZMod P) = r.1) ×ˢ
          ((Icc 1 (P * M)).filter fun x : ℕ => (x : ZMod P) = r.2.1) ×ˢ
          ((Icc 1 (P * M)).filter fun x : ℕ => (x : ZMod P) = r.2.2)).card := by
          apply card_le_card
          intro t ht
          simp only [mem_filter, mem_product] at ht ⊢
          obtain ⟨⟨⟨h1, h2, h3⟩, _⟩, h4⟩ := ht
          rw [← h4]
          exact ⟨⟨h1, rfl⟩, ⟨h2, rfl⟩, ⟨h3, rfl⟩⟩
      _ ≤ M * (M * M) := by
          rw [card_product, card_product]
          exact Nat.mul_le_mul (residue_count P M hP _)
            (Nat.mul_le_mul (residue_count P M hP _) (residue_count P M hP _))
      _ = M ^ 3 := by ring

/-- Steps 5 to 7. -/
lemma density (e D P : ℕ) (hD : 0 < D) (hP : 0 < P) (hcop : D.Coprime P)
    (h : ∀ k, Chaotic (e + k * D)) : P ^ 2 ≤ D * G (ZMod P) := by
  classical
  -- a first multiple of `P`
  obtain ⟨k0, hk0P, hk0⟩ : ∃ k0 < P, P ∣ e + k0 * D := by
    haveI : NeZero P := ⟨hP.ne'⟩
    have hu : IsUnit (D : ZMod P) := (ZMod.isUnit_iff_coprime D P).2 hcop
    obtain ⟨u, hu⟩ := hu
    refine ⟨(-(e : ZMod P) * (u⁻¹ : (ZMod P)ˣ)).val, ZMod.val_lt _, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul]; ring
  -- the count for every `M`
  have key : ∀ M J : ℕ, e + J * (P * D) ≤ (P * M) ^ 3 → J ≤ M ^ 3 * G (ZMod P) := by
    intro M J hJ
    refine le_trans ?_ (triple_count P M hP)
    choose a b c hc hcb hba habc using h
    have h1 : (range J).card ≤ ((Icc 1 (P * M) ×ˢ Icc 1 (P * M) ×ˢ Icc 1 (P * M)).filter
      fun t : ℕ × ℕ × ℕ => P ∣ t.1 ^ 3 + t.2.1 ^ 3 + t.1 * t.2.1 * t.2.2).card := by
      apply card_le_card_of_injOn (fun j => (a (k0 + j * P), b (k0 + j * P), c (k0 + j * P)))
      · intro j hj
        have hj := mem_range.1 (mem_coe.1 hj)
        obtain ⟨k, hk⟩ : ∃ k, k = k0 + j * P := ⟨_, rfl⟩
        simp only [← hk]
        have h2 : e + k * D ≤ (P * M) ^ 3 := by
          refine le_trans ?_ hJ
          have h3 : k ≤ J * P := by
            have : (j + 1) * P ≤ J * P := Nat.mul_le_mul_right P hj
            rw [hk]; nlinarith
          have h4 : k * D ≤ J * P * D := Nat.mul_le_mul_right D h3
          rw [← mul_assoc]; omega
        have h3 : a k ≤ P * M := by
          by_contra hlt
          push Not at hlt
          have h4 := Nat.pow_lt_pow_left hlt (by norm_num : 3 ≠ 0)
          have h5 := habc k
          omega
        have h4 := hc k
        have h5 := hcb k
        have h6 := hba k
        apply mem_coe.2
        simp only [mem_filter, mem_product, mem_Icc]
        refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
        rw [← habc k, hk]
        have : e + (k0 + j * P) * D = (e + k0 * D) + P * (j * D) := by ring
        rw [this]
        exact dvd_add hk0 (dvd_mul_right _ _)
      · intro j _ j' _ hjj
        simp only [Prod.mk.injEq] at hjj
        have h2 := habc (k0 + j * P)
        rw [hjj.1, hjj.2.1, hjj.2.2, ← habc (k0 + j' * P)] at h2
        have h3 := Nat.eq_of_mul_eq_mul_right hD (Nat.add_left_cancel h2)
        exact Nat.eq_of_mul_eq_mul_right hP (Nat.add_left_cancel h3)
    rwa [card_range] at h1
  -- let `M` grow
  by_contra hlt
  push Not at hlt
  set M := e + P * D + 1 with hM
  have hPD : 0 < P * D := Nat.mul_pos hP hD
  have hM1 : 1 ≤ M := by omega
  have hMM : M ≤ M ^ 3 := Nat.le_self_pow (by norm_num) M
  have hbig : e + (M ^ 3 * G (ZMod P) + 1) * (P * D) ≤ (P * M) ^ 3 := by
    have h1 : (D * G (ZMod P) + 1) * (P * M ^ 3) ≤ P ^ 2 * (P * M ^ 3) := Nat.mul_le_mul_right _ hlt
    have h2 : (P * M) ^ 3 = P ^ 2 * (P * M ^ 3) := by ring
    have h3 : M ^ 3 ≤ P * M ^ 3 := Nat.le_mul_of_pos_left _ hP
    rw [h2]
    calc e + (M ^ 3 * G (ZMod P) + 1) * (P * D) = D * G (ZMod P) * (P * M ^ 3) + (e + P * D) := by ring
      _ ≤ D * G (ZMod P) * (P * M ^ 3) + P * M ^ 3 := by omega
      _ = (D * G (ZMod P) + 1) * (P * M ^ 3) := by ring
      _ ≤ _ := h1
  have := key M _ hbig
  omega

/-- Step 8. -/
lemma sum_bound (D : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (h : (∏ p ∈ Q, p) ^ 2 ≤ D * ∏ p ∈ Q, (p ^ 2 - p + 1)) : ∑ p ∈ Q, (1 : ℝ) / p ≤ 2 * D := by
  have h1 : ∀ p ∈ Q, ((p ^ 2 - p + 1 : ℕ) : ℝ) * (1 + 1 / (2 * p)) ≤ (p : ℝ) ^ 2 := by
    intro p hp
    have hp2 := (hQ p hp).two_le
    have hpp : p ≤ p ^ 2 := by nlinarith
    have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    push_cast [Nat.cast_sub hpp]
    have hp0 : (0 : ℝ) < p := by linarith
    rw [← sub_nonneg]
    have : (p : ℝ) ^ 2 - ((p : ℝ) ^ 2 - p + 1) * (1 + 1 / (2 * p)) = ((p : ℝ) ^ 2 - p - 1) / (2 * p) := by
      field_simp; ring
    rw [this]
    apply div_nonneg _ (by positivity)
    nlinarith
  have h2 : (∏ p ∈ Q, ((p ^ 2 - p + 1 : ℕ) : ℝ)) * ∏ p ∈ Q, (1 + 1 / (2 * (p : ℝ))) ≤ ∏ p ∈ Q, (p : ℝ) ^ 2 := by
    rw [← prod_mul_distrib]
    exact prod_le_prod₀ (fun p _ => by positivity) h1
  have h3 : 1 + ∑ p ∈ Q, 1 / (2 * (p : ℝ)) ≤ ∏ p ∈ Q, (1 + 1 / (2 * (p : ℝ))) := by
    clear h h1 h2 hQ
    classical
    induction Q using Finset.induction_on with
    | empty => simp
    | insert q Q hq ih =>
      rw [sum_insert hq, prod_insert hq]
      have h4 : (0 : ℝ) ≤ 1 / (2 * (q : ℝ)) := by positivity
      have h5 : (0 : ℝ) ≤ ∑ p ∈ Q, 1 / (2 * (p : ℝ)) := sum_nonneg fun p _ => by positivity
      nlinarith
  have h4 : ((∏ p ∈ Q, (p : ℝ) ^ 2)) ≤ D * ∏ p ∈ Q, ((p ^ 2 - p + 1 : ℕ) : ℝ) := by
    rw [prod_pow]
    have h' : (((∏ p ∈ Q, p) ^ 2 : ℕ) : ℝ) ≤ ((D * ∏ p ∈ Q, (p ^ 2 - p + 1) : ℕ) : ℝ) := Nat.cast_le.2 h
    rwa [Nat.cast_pow, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod] at h'
  have h5 : 0 < ∏ p ∈ Q, ((p ^ 2 - p + 1 : ℕ) : ℝ) := prod_pos fun p _ => by positivity
  have h6 : ∏ p ∈ Q, (1 + 1 / (2 * (p : ℝ))) ≤ D := by
    apply le_of_mul_le_mul_left _ h5
    rw [mul_comm _ (D : ℝ)]
    exact h2.trans h4
  have h7 : ∑ p ∈ Q, 1 / (2 * (p : ℝ)) = (∑ p ∈ Q, (1 : ℝ) / p) / 2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro p hp
    have : (p : ℝ) ≠ 0 := by exact_mod_cast (hQ p hp).ne_zero
    field_simp
  rw [h7] at h3
  linarith

/-- USA TST 2026 Problem 6. There is no infinite increasing arithmetic progression
`e, e + D, e + 2D, ...` (with `D > 0`) of chaotic positive integers only. (Chaotic numbers are
positive, so the terms are natural numbers.) -/
theorem tst2026_p6 : ¬ ∃ e D : ℕ, 0 < D ∧ ∀ k : ℕ, Chaotic (e + k * D) := by
  classical
  rintro ⟨e, D, hD, h⟩
  have hbound : ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ ¬ p ∣ D) → ∑ p ∈ Q, (1 : ℝ) / p ≤ 2 * D := by
    intro Q hQ
    have hQ1 : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1
    apply sum_bound D Q hQ1
    refine (density e D _ hD (prod_pos fun p hp => (hQ1 p hp).pos) ?_ h).trans
      (Nat.mul_le_mul_left D (G_prod Q hQ1))
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((Nat.Prime.coprime_iff_not_dvd (hQ p hp).1).2 (hQ p hp).2).symm
  -- step 10
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := 2 * (D : ℝ) + ∑ p ∈ D.divisors, (1 : ℝ) / p)
  · intro n; exact Set.indicator_nonneg (fun _ _ => by positivity) n
  · intro u
    have h1 : ∑ x ∈ u, Set.indicator {p | Nat.Prime p} (fun n : ℕ => (1 : ℝ) / n) x
        = ∑ x ∈ u.filter Nat.Prime, (1 : ℝ) / x := by
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      simp [Set.indicator_apply]
    rw [h1, ← sum_filter_not_add_sum_filter _ (fun p => p ∣ D)]
    apply add_le_add
    · apply hbound
      intro p hp
      rw [mem_filter, mem_filter] at hp
      exact ⟨hp.1.2, hp.2⟩
    · apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [mem_filter] at hp
        exact Nat.mem_divisors.2 ⟨hp.2, hD.ne'⟩
      · intro p _ _; positivity

#print axioms tst2026_p6
