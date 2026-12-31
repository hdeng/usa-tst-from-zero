import Mathlib

open Finset

/-- The majority of 2k + 1 binary strings of length n: bit i is 1 exactly when more than k of the
strings have a 1 there. -/
def majority {n k : ℕ} (x : Fin (2 * k + 1) → Fin n → Bool) : Fin n → Bool :=
  fun i => decide (k < #{j | x j i = true})

/-- The majority bit is the most common bit: it appears more often than the other bit. -/
lemma majority_most_common {n k : ℕ} (x : Fin (2 * k + 1) → Fin n → Bool) (i : Fin n) :
    #{j | x j i = !(majority x i)} < #{j | x j i = majority x i} := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k + 1))))
    (fun j => x j i = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
  by_cases hk : k < #{j | x j i = true}
  · have : majority x i = true := by simp [majority, hk]
    rw [this]; simp only [Bool.not_true]; omega
  · have : majority x i = false := by simp [majority, hk]
    rw [this]; simp only [Bool.not_false]; omega

lemma majority_card {n k : ℕ} (x : Fin (2 * k + 1) → Fin n → Bool) (i : Fin n) :
    k < #{j | x j i = majority x i} := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k + 1))))
    (fun j => x j i = majority x i)
  have h2 := majority_most_common x i
  have h3 : (univ.filter fun j => ¬ x j i = majority x i)
      = univ.filter fun j => x j i = !(majority x i) := by
    ext j; simp only [mem_filter, mem_univ, true_and]
    cases x j i <;> cases majority x i <;> simp
  rw [h3, card_univ, Fintype.card_fin] at h
  omega

/-- k copies of x, k copies of y and one z: two agreeing bits win. -/
lemma three {n k : ℕ} (hk : 0 < k) (S : Set (Fin n → Bool))
    (hS : ∀ x : Fin (2 * k + 1) → Fin n → Bool, (∀ j, x j ∈ S) → majority x ∈ S)
    (x y z t : Fin n → Bool) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (I : Finset (Fin n))
    (h : ∀ i ∈ I, (x i = t i ∧ y i = t i) ∨ (x i = t i ∧ z i = t i) ∨ (y i = t i ∧ z i = t i)) :
    ∃ s ∈ S, ∀ i ∈ I, s i = t i := by
  let f : Fin (2 * k + 1) → Fin n → Bool :=
    fun j => if (j : ℕ) < k then x else if (j : ℕ) < 2 * k then y else z
  refine ⟨majority f, hS f fun j => by simp only [f]; split_ifs <;> assumption, fun i hi => ?_⟩
  -- the indices that agree with t number more than k
  have big : k < #{j | f j i = t i} := by
    have cA : #(univ.filter fun j : Fin (2 * k + 1) => (j : ℕ) < k) = k := by
      rw [Fin.card_filter_val_lt]; omega
    have cB : #(univ.filter fun j : Fin (2 * k + 1) => (j : ℕ) < 2 * k) = 2 * k := by
      rw [Fin.card_filter_val_lt]; omega
    have cN := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k + 1))))
      (fun j => (j : ℕ) < k)
    rw [cA, card_univ, Fintype.card_fin] at cN
    rcases h i hi with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · have : (univ.filter fun j : Fin (2 * k + 1) => (j : ℕ) < 2 * k) ⊆
          univ.filter fun j => f j i = t i := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        simp only [f]; split_ifs <;> assumption
      have := card_le_card this
      omega
    · have : insert (Fin.last (2 * k)) (univ.filter fun j : Fin (2 * k + 1) => (j : ℕ) < k) ⊆
          univ.filter fun j => f j i = t i := by
        intro j hj
        simp only [mem_insert, mem_filter, mem_univ, true_and] at hj ⊢
        rcases hj with rfl | hj
        · have h1 : ¬ 2 * k < k := by omega
          simp [f, h1, b]
        · simp [f, hj, a]
      have := card_le_card this
      rw [card_insert_of_notMem (by simp; omega), cA] at this
      omega
    · have : (univ.filter fun j : Fin (2 * k + 1) => ¬ (j : ℕ) < k) ⊆
          univ.filter fun j => f j i = t i := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        simp only [f, ite_eq_right hj]; split_ifs <;> assumption
      have := card_le_card this
      omega
  by_contra hne
  have h1 := majority_card f i
  have h2 : Disjoint (univ.filter fun j => f j i = t i)
      (univ.filter fun j => f j i = majority f i) := by
    rw [disjoint_filter]
    intro j _ h3 h4
    exact hne (h4.symm.trans h3)
  have h5 := card_le_univ ((univ.filter fun j => f j i = t i) ∪
      (univ.filter fun j => f j i = majority f i))
  rw [card_union_of_disjoint h2, Fintype.card_fin] at h5
  omega

/-- USA TST 2018 Problem 4. S is a set of binary strings of length n. Suppose that for some
positive k the majority of any 2k + 1 strings of S (repetition allowed) is in S. Then the same
holds for every positive number m in place of k. (`majority_most_common` confirms that `majority`
picks the more common bit in each position.) -/
theorem tst2018_p4 (n : ℕ) (_hn : 0 < n) (S : Set (Fin n → Bool))
    (h : ∃ k : ℕ, 0 < k ∧
      ∀ x : Fin (2 * k + 1) → Fin n → Bool, (∀ j, x j ∈ S) → majority x ∈ S) :
    ∀ m : ℕ, 0 < m →
      ∀ x : Fin (2 * m + 1) → Fin n → Bool, (∀ j, x j ∈ S) → majority x ∈ S := by
  obtain ⟨k, hk, hS⟩ := h
  intro m _ x hx
  -- any two coordinates of the target are matched together by one of the given strings
  have two : ∀ a b, ∃ s ∈ S, s a = majority x a ∧ s b = majority x b := by
    intro a b
    by_contra hc
    push Not at hc
    have hd : Disjoint (univ.filter fun j => x j a = majority x a)
        (univ.filter fun j => x j b = majority x b) := by
      rw [disjoint_filter]
      intro j _ h1 h2
      exact hc (x j) (hx j) h1 h2
    have h5 := card_le_univ ((univ.filter fun j => x j a = majority x a) ∪
      (univ.filter fun j => x j b = majority x b))
    rw [card_union_of_disjoint hd, Fintype.card_fin] at h5
    have := majority_card x a
    have := majority_card x b
    omega
  have all : ∀ c : ℕ, ∀ I : Finset (Fin n), #I = c → ∃ s ∈ S, ∀ i ∈ I, s i = majority x i := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro I hI
      by_cases h2 : 2 < #I
      · obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := two_lt_card_iff.mp h2
        have er : ∀ q ∈ I, ∃ s ∈ S, ∀ i ∈ I.erase q, s i = majority x i := fun q hq =>
          ih (#(I.erase q)) (by rw [← hI]; exact card_erase_lt_of_mem hq) _ rfl
        obtain ⟨s1, m1, e1⟩ := er a ha
        obtain ⟨s2, m2, e2⟩ := er b hb
        obtain ⟨s3, m3, e3⟩ := er d hd
        refine three hk S hS s1 s2 s3 _ m1 m2 m3 I fun i hi => ?_
        by_cases ia : i = a
        · subst ia
          exact Or.inr (Or.inr ⟨e2 i (mem_erase.mpr ⟨hab, hi⟩), e3 i (mem_erase.mpr ⟨had, hi⟩)⟩)
        · by_cases ib : i = b
          · subst ib
            exact Or.inr (Or.inl ⟨e1 i (mem_erase.mpr ⟨ia, hi⟩), e3 i (mem_erase.mpr ⟨hbd, hi⟩)⟩)
          · exact Or.inl ⟨e1 i (mem_erase.mpr ⟨ia, hi⟩), e2 i (mem_erase.mpr ⟨ib, hi⟩)⟩
      · have h3 : #I = 0 ∨ #I = 1 ∨ #I = 2 := by omega
        rcases h3 with h3 | h3 | h3
        · rw [card_eq_zero] at h3
          exact ⟨x 0, hx 0, by simp [h3]⟩
        · obtain ⟨a, rfl⟩ := card_eq_one.mp h3
          obtain ⟨s, hs, h4, -⟩ := two a a
          exact ⟨s, hs, by simpa using h4⟩
        · obtain ⟨a, b, -, rfl⟩ := card_eq_two.mp h3
          obtain ⟨s, hs, h4, h5⟩ := two a b
          exact ⟨s, hs, by simp [h4, h5]⟩
  obtain ⟨s, hs, h⟩ := all _ univ rfl
  have : majority x = s := funext fun i => (h i (mem_univ i)).symm
  rw [this]; exact hs

#print axioms tst2018_p4
