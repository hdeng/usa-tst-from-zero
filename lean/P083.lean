import Mathlib

open Finset

/-- Consecutive strips, one of length `d` for each `d ∈ D`, starting at `a`: a number coprime to
`n` in the strip of length `d` is coprime to `d`, so there are at most `φ d` of them. -/
lemma strips (n : ℕ) (D : Finset ℕ) (hD : ∀ d ∈ D, d ∣ n) : ∀ a : ℕ,
    #{x ∈ Ico a (a + ∑ d ∈ D, d) | n.Coprime x} ≤ ∑ d ∈ D, d.totient := by
  classical
  induction D using Finset.induction_on with
  | empty => intro a; simp
  | insert d D hd ih =>
    intro a
    rw [sum_insert hd, sum_insert hd]
    have h1 : Ico a (a + (d + ∑ d ∈ D, d)) = Ico a (a + d) ∪ Ico (a + d) (a + d + ∑ d ∈ D, d) := by
      rw [Ico_union_Ico_eq_Ico (by omega) (by omega), add_assoc]
    rw [h1, filter_union]
    refine le_trans (card_union_le _ _) (add_le_add ?_ ?_)
    · rw [← Nat.filter_coprime_Ico_eq_totient d a]
      apply card_le_card
      intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨hx.1, Nat.Coprime.coprime_dvd_left (hD d (mem_insert_self _ _)) hx.2⟩
    · exact ih (fun e he => hD e (mem_insert_of_mem he)) (a + d)

/-- For prime powers the bound for the strips is an equality. -/
lemma strips_eq (n : ℕ) (D : Finset ℕ) (hD : ∀ d ∈ D, ∀ x, n.Coprime x ↔ d.Coprime x) : ∀ a : ℕ,
    #{x ∈ Ico a (a + ∑ d ∈ D, d) | n.Coprime x} = ∑ d ∈ D, d.totient := by
  classical
  induction D using Finset.induction_on with
  | empty => intro a; simp
  | insert d D hd ih =>
    intro a
    rw [sum_insert hd, sum_insert hd]
    have h1 : Ico a (a + (d + ∑ d ∈ D, d)) = Ico a (a + d) ∪ Ico (a + d) (a + d + ∑ d ∈ D, d) := by
      rw [Ico_union_Ico_eq_Ico (by omega) (by omega), add_assoc]
    have hdis : Disjoint {x ∈ Ico a (a + d) | n.Coprime x}
        {x ∈ Ico (a + d) (a + d + ∑ d ∈ D, d) | n.Coprime x} :=
      disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)
    rw [h1, filter_union, card_union_of_disjoint hdis,
      ih (fun e he => hD e (mem_insert_of_mem he)) (a + d),
      ← Nat.filter_coprime_Ico_eq_totient d a]
    congr 2
    apply filter_congr
    intro x _
    exact hD d (mem_insert_self _ _) x

/-- The number of positive integers below `N` that are coprime to `n`. -/
lemma count_eq (n N : ℕ) (hN : 1 ≤ N) :
    Nat.count (fun k => 0 < k ∧ n.Coprime k) N = #{x ∈ Ico 1 N | n.Coprime x} := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext x
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h1, h3⟩

/-- USA TST 2018 Problem 1. Let `n ≥ 2`. The `n`-th smallest positive integer relatively prime to
`n` is at least `σ(n)`, the sum of the positive divisors of `n`, with equality exactly when `n` is a
power of a prime (`n = p ^ e` with `e ≥ 1`).
`Nat.nth P 0, Nat.nth P 1, ...` lists the numbers with property `P` in increasing order, so the
`n`-th smallest one is `Nat.nth P (n - 1)`. -/
theorem tst2018_p1 (n : ℕ) (hn : 2 ≤ n) :
    ∑ d ∈ n.divisors, d ≤ Nat.nth (fun k => 0 < k ∧ n.Coprime k) (n - 1) ∧
      (∑ d ∈ n.divisors, d = Nat.nth (fun k => 0 < k ∧ n.Coprime k) (n - 1) ↔
        ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ n = p ^ e) := by
  classical
  have hn0 : n ≠ 0 := by omega
  set P : ℕ → Prop := fun k => 0 < k ∧ n.Coprime k with hP
  -- there are infinitely many such numbers
  have hinf : (Set.ofPred P).Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    have h1 : P (n * (B + 1) + 1) := ⟨by omega, by simp⟩
    have h2 := hB h1
    nlinarith
  have h1mem : 1 ∈ n.divisors := Nat.one_mem_divisors.2 hn0
  set D := n.divisors.erase 1 with hD
  have hDdvd : ∀ d ∈ D, d ∣ n := fun d hd => Nat.dvd_of_mem_divisors (mem_of_mem_erase hd)
  have hsum : 1 + ∑ d ∈ D, d = ∑ d ∈ n.divisors, d := add_sum_erase _ (fun d => d) h1mem
  have hphi : 1 + ∑ d ∈ D, d.totient = n := by
    have := add_sum_erase n.divisors Nat.totient h1mem
    rw [Nat.totient_one] at this
    rw [hD, this, Nat.sum_totient]
  set σ := ∑ d ∈ n.divisors, d with hσ
  have hσ1 : 1 ≤ σ := by omega
  have hle : σ ≤ Nat.nth P (n - 1) := by
    rw [← Nat.count_le_iff_le_nth hinf, count_eq n σ hσ1]
    have := strips n D hDdvd 1
    rw [hsum] at this
    omega
  refine ⟨hle, ?_, ?_⟩
  · -- two different primes give a strict inequality
    intro heq
    by_contra hnot
    have hnpp : ¬ IsPrimePow n := by
      rw [isPrimePow_nat_iff]
      rintro ⟨p, k, hp, hk, h⟩
      exact hnot ⟨p, k, hp, hk, h.symm⟩
    obtain ⟨p, q, hp, hq, hpn, hqn, hpq⟩ : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧ p < q := by
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      rw [isPrimePow_iff_unique_prime_dvd] at hnpp
      by_contra hall
      apply hnpp
      refine ⟨p, ⟨hp, hpn⟩, ?_⟩
      rintro q ⟨hq, hqn⟩
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact hall ⟨q, p, hq, hp, hqn, hpn, h⟩
      · exact hall ⟨p, q, hp, hq, hpn, hqn, h⟩
    have hqD : q ∈ D := mem_erase.2 ⟨hq.one_lt.ne', Nat.mem_divisors.2 ⟨hqn, hn0⟩⟩
    have hs1 : q + ∑ d ∈ D.erase q, d = ∑ d ∈ D, d := add_sum_erase D (fun d => d) hqD
    have hs2 : q.totient + ∑ d ∈ D.erase q, d.totient = ∑ d ∈ D, d.totient :=
      add_sum_erase D Nat.totient hqD
    -- the strip `1, ..., q` contains `p`, which is coprime to `q` but not to `n`
    have hfirst : #{x ∈ Ico 1 (1 + q) | n.Coprime x} < q.totient := by
      rw [← Nat.filter_coprime_Ico_eq_totient q 1]
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · refine ⟨p, ?_, ?_⟩
        · rw [mem_filter, mem_Ico]
          exact ⟨⟨hp.pos, by omega⟩, (Nat.coprime_primes hq hp).2 (by omega)⟩
        · rw [mem_filter]
          rintro ⟨-, h⟩
          exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hpn dvd_rfl)
      · intro x hx
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, Nat.Coprime.coprime_dvd_left hqn hx.2⟩
    have hrest := strips n (D.erase q) (fun d hd => hDdvd d (mem_of_mem_erase hd)) (1 + q)
    have hcount : #{x ∈ Ico 1 σ | n.Coprime x} ≤
        #{x ∈ Ico 1 (1 + q) | n.Coprime x}
          + #{x ∈ Ico (1 + q) (1 + q + ∑ d ∈ D.erase q, d) | n.Coprime x} := by
      rw [← hsum, ← hs1, ← add_assoc, ← Ico_union_Ico_eq_Ico (a := 1) (b := 1 + q) (by omega)
        (by omega), filter_union]
      exact card_union_le _ _
    have hc : Nat.count P (σ + 1) ≤ n - 1 := by
      rw [Nat.count_succ, count_eq n σ hσ1]
      split_ifs <;> omega
    rw [Nat.count_le_iff_le_nth hinf] at hc
    omega
  · -- prime powers
    rintro ⟨p, e, hp, he, hpe⟩
    have hcop : ∀ d ∈ D, ∀ x, n.Coprime x ↔ d.Coprime x := by
      intro d hd x
      obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 (hpe ▸ hDdvd d hd)
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · exact absurd (by rw [hk, h, pow_zero]) (ne_of_mem_erase hd)
        · exact h
      rw [hk, hpe, Nat.coprime_pow_left_iff he, Nat.coprime_pow_left_iff hk0]
    have hcount : Nat.count P σ = n - 1 := by
      rw [count_eq n σ hσ1, ← hsum, strips_eq n D hcop 1]
      omega
    have hσP : P σ := by
      refine ⟨hσ1, ?_⟩
      rw [hpe, Nat.coprime_pow_left_iff he, hp.coprime_iff_not_dvd, ← hsum]
      intro h
      have h2 : p ∣ ∑ d ∈ D, d := by
        apply dvd_sum
        intro d hd
        obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 (hpe ▸ hDdvd d hd)
        have hk0 : k ≠ 0 := by
          rintro rfl
          exact absurd (by rw [hk, pow_zero]) (ne_of_mem_erase hd)
        rw [hk]; exact dvd_pow_self p hk0
      exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_left h2).1 h))
    rw [← hcount, Nat.nth_count hσP]

#print axioms tst2018_p1
