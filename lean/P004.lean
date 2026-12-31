import Mathlib

open Finset

/-- The tower `b, b^b, b^(b^b), ...`. -/
def tower (b : ℕ) : ℕ → ℕ
  | 0 => b
  | k + 1 => b ^ tower b k

/-- Steps 3 and 4: the powers of `b` modulo `a` run into a loop of length `c < a`. -/
lemma loop (a b : ℕ) (ha : 2 ≤ a) : ∃ s c : ℕ, 0 < c ∧ c < a ∧
    ∀ e f, s ≤ e → s ≤ f → e ≡ f [MOD c] → (b : ZMod a) ^ e = (b : ZMod a) ^ f := by
  haveI : NeZero a := ⟨by omega⟩
  by_cases h0 : ∃ i, (b : ZMod a) ^ i = 0
  · obtain ⟨i, hi⟩ := h0
    refine ⟨i, 1, one_pos, by omega, fun e f he hf _ => ?_⟩
    rw [pow_eq_zero_of_le he hi, pow_eq_zero_of_le hf hi]
  · push Not at h0
    have hc : ((univ : Finset (ZMod a)).erase 0).card < (range a).card := by
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, card_range]; omega
    obtain ⟨i, hi, j, hj, hij, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
      (f := fun i => (b : ZMod a) ^ i) (fun i _ => by simpa using h0 i)
    have key : ∀ i j, i < j → j < a → (b : ZMod a) ^ i = (b : ZMod a) ^ j → ∃ s c : ℕ, 0 < c ∧ c < a ∧
        ∀ e f, s ≤ e → s ≤ f → e ≡ f [MOD c] → (b : ZMod a) ^ e = (b : ZMod a) ^ f := by
      intro i j hij hj h
      have h1 : ∀ e k, i ≤ e → (b : ZMod a) ^ (e + (j - i) * k) = (b : ZMod a) ^ e := by
        intro e k he
        induction k with
        | zero => simp
        | succ k ih =>
          obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show i ≤ e + (j - i) * k by omega)
          rw [mul_add, mul_one, ← add_assoc, ← ih, hw,
            show i + w + (j - i) = j + w by omega, pow_add, pow_add, h]
      have h2 : ∀ e f, i ≤ e → e ≤ f → e ≡ f [MOD (j - i)] → (b : ZMod a) ^ e = (b : ZMod a) ^ f := by
        intro e f he hef hm
        obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hef).1 hm
        rw [show f = e + (j - i) * k by omega, h1 e k he]
      refine ⟨i, j - i, by omega, by omega, fun e f he hf hm => ?_⟩
      rcases le_total e f with h3 | h3
      · exact h2 e f he h3 hm
      · exact (h2 f e hf h3 hm.symm).symm
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact key i j h1 (mem_range.1 hj) h
    · exact key j i h1 (mem_range.1 hi) h.symm

/-- The claim: the towers are eventually constant modulo every `a`. -/
lemma settles (b : ℕ) (hb : 2 ≤ b) (a : ℕ) (ha : 0 < a) :
    ∃ K, ∀ k, K ≤ k → tower b k ≡ tower b (k + 1) [MOD a] := by
  have hgrow : ∀ k, k ≤ tower b k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have : tower b k < b ^ tower b k := Nat.lt_pow_self (by omega)
      show k + 1 ≤ b ^ tower b k
      omega
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  rcases Nat.lt_or_ge a 2 with h1 | h1
  · have : a = 1 := by omega
    subst this
    exact ⟨0, fun k _ => Nat.modEq_one⟩
  · obtain ⟨s, c, hc0, hca, hloop⟩ := loop a b h1
    obtain ⟨K, hK⟩ := ih c hca hc0
    refine ⟨max K s + 1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h2 := hloop (tower b k) (tower b (k + 1)) ((show s ≤ k by omega).trans (hgrow k))
      ((show s ≤ k + 1 by omega).trans (hgrow _)) (hK k (by omega))
    rw [← ZMod.natCast_eq_natCast_iff]
    show ((b ^ tower b k : ℕ) : ZMod a) = ((b ^ tower b (k + 1) : ℕ) : ZMod a)
    push_cast
    exact h2

/-- USA TST 2007 Problem 4. There are no positive integers `a` and `b` such that `a` does not divide
`b ^ n - n` for all positive integers `n`. -/
theorem tst2007_p4 :
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ, 0 < n → ¬ (a : ℤ) ∣ (b : ℤ) ^ n - n := by
  rintro ⟨a, b, ha, hb, h⟩
  rcases Nat.lt_or_ge b 2 with h1 | h1
  · have : b = 1 := by omega
    subst this
    exact h 1 one_pos (by simp)
  · obtain ⟨K, hK⟩ := settles b h1 a ha
    have hpos : 0 < tower b K := by cases K <;> simp only [tower] <;> positivity
    apply h _ hpos
    have h2 := (Nat.modEq_iff_dvd.1 (hK K le_rfl))
    simpa [tower] using h2

#print axioms tst2007_p4
