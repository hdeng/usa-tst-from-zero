import Mathlib

open Finset

/-- The sequences a_1, …, a_n of positive integers with sum m. -/
def seqs (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => range (m + 1)).filter fun a => (∀ i, 0 < a i) ∧ ∑ i, a i = m

lemma mem_seqs {n m : ℕ} {a : Fin n → ℕ} : a ∈ seqs n m ↔ (∀ i, 0 < a i) ∧ ∑ i, a i = m := by
  unfold seqs
  rw [mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  rw [mem_range, ← h.2]
  exact Nat.lt_succ_of_le (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i))

/-- The left side of the problem. -/
def lhs (n m : ℕ) : ℤ := ∑ a ∈ seqs n m, ∏ i : Fin n, ((i : ℕ) + 1 : ℤ) ^ a i

/-- The right side of the problem, with j letters used in place of j letters missing. -/
def rhs (n m : ℕ) : ℤ := ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n + j) * n.choose j * (j : ℤ) ^ m

lemma lhs_rec (n m : ℕ) : lhs (n + 1) (m + 1) = (n + 1) * (lhs (n + 1) m + lhs n m) := by
  unfold lhs
  rw [← sum_filter_add_sum_filter_not (seqs (n + 1) (m + 1)) (fun a => 2 ≤ a (Fin.last n)),
    mul_add, mul_sum, mul_sum]
  congr 1
  · refine sum_bij' (fun a _ => Fin.snoc (Fin.init a) (a (Fin.last n) - 1))
      (fun a _ => Fin.snoc (Fin.init a) (a (Fin.last n) + 1)) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [mem_filter, mem_seqs, Fin.sum_univ_castSucc] at ha
      rw [mem_seqs, Fin.sum_univ_castSucc, Fin.forall_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
      exact ⟨⟨fun i => ha.1.1 _, by omega⟩, by omega⟩
    · intro a ha
      rw [mem_seqs, Fin.sum_univ_castSucc] at ha
      rw [mem_filter, mem_seqs, Fin.sum_univ_castSucc, Fin.forall_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
      have := ha.1 (Fin.last n)
      exact ⟨⟨⟨fun i => ha.1 _, by omega⟩, by omega⟩, by omega⟩
    · intro a ha
      rw [mem_filter] at ha
      simp only [Fin.snoc_last, Fin.init_snoc]
      rw [Nat.sub_add_cancel (by omega), Fin.snoc_init_self]
    · intro a ha
      simp only [Fin.snoc_last, Fin.init_snoc, Nat.add_sub_cancel]
      rw [Fin.snoc_init_self]
    · intro a ha
      rw [mem_filter] at ha
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init, Fin.val_last, Fin.val_castSucc]
      obtain ⟨c, hc⟩ : ∃ c, a (Fin.last n) = c + 1 := ⟨a (Fin.last n) - 1, by omega⟩
      rw [hc, Nat.add_sub_cancel, pow_succ]; ring
  · refine sum_bij' (fun a _ => Fin.init a) (fun a _ => Fin.snoc a 1) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [mem_filter, mem_seqs, Fin.sum_univ_castSucc] at ha
      rw [mem_seqs]
      have := ha.1.1 (Fin.last n)
      exact ⟨fun i => ha.1.1 _, by simp only [Fin.init]; omega⟩
    · intro a ha
      rw [mem_seqs] at ha
      rw [mem_filter, mem_seqs, Fin.sum_univ_castSucc, Fin.forall_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨⟨⟨ha.1, by omega⟩, by omega⟩, by omega⟩
    · intro a ha
      rw [mem_filter, mem_seqs] at ha
      have h1 := ha.1.1 (Fin.last n)
      have : a (Fin.last n) = 1 := by omega
      have h2 := Fin.snoc_init_self a
      rw [this] at h2
      exact h2
    · intro a ha
      rw [Fin.init_snoc]
    · intro a ha
      rw [mem_filter, mem_seqs] at ha
      have h1 := ha.1.1 (Fin.last n)
      have : a (Fin.last n) = 1 := by omega
      rw [Fin.prod_univ_castSucc, this]
      simp only [Fin.init, Fin.val_last, Fin.val_castSucc]
      ring

lemma rhs_rec (n m : ℕ) : rhs (n + 1) (m + 1) = (n + 1) * (rhs (n + 1) m + rhs n m) := by
  have e : rhs n m = ∑ j ∈ range (n + 1 + 1), (-1 : ℤ) ^ (n + j) * n.choose j * (j : ℤ) ^ m := by
    rw [sum_range_succ, Nat.choose_succ_self]; simp [rhs]
  rw [e]
  unfold rhs
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases j with _ | j
  · simp only [Nat.choose_zero_right]; push_cast; ring
  · have h1 : ((n + 1 : ℕ) : ℤ) * n.choose j = (n + 1).choose (j + 1) * ((j + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n j
    have h2 : (((n + 1).choose (j + 1) : ℕ) : ℤ) = n.choose j + n.choose (j + 1) := by
      exact_mod_cast Nat.choose_succ_succ n j
    have h3 : (n.choose (j + 1) : ℤ) = (n + 1).choose (j + 1) - n.choose j := by linarith
    rw [h3]
    push_cast at h1 ⊢
    linear_combination ((-1 : ℤ) ^ (n + (j + 1)) * ((j : ℤ) + 1) ^ m) * h1

lemma lhs_eq_rhs : ∀ m n, lhs n m = rhs n m := by
  intro m
  induction m with
  | zero =>
    intro n
    have h1 : rhs n 0 = (-1) ^ n * (-1 + 1) ^ n := by
      unfold rhs
      rw [add_pow, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    rcases n with _ | n
    · have : seqs 0 0 = {Fin.elim0} := by
        ext a; rw [mem_seqs, mem_singleton]
        simp [Subsingleton.elim a Fin.elim0]
      rw [h1]; simp [lhs, this]
    · have : seqs (n + 1) 0 = ∅ := by
        ext a; rw [mem_seqs]
        simp only [notMem_empty, iff_false]
        rintro ⟨h2, h3⟩
        have := sum_eq_zero_iff.mp h3 0 (mem_univ _)
        have := h2 0
        omega
      rw [h1]; simp [lhs, this]
  | succ m ih =>
    intro n
    rcases n with _ | n
    · have : seqs 0 (m + 1) = ∅ := by
        ext a; rw [mem_seqs]; simp
      simp [lhs, rhs, this]
    · rw [lhs_rec, rhs_rec, ih, ih]

/-- USA TST 2010 Problem 8. Let m ≥ n be positive integers and let S be the set of all sequences
(a_1, …, a_n) of positive integers with a_1 + … + a_n = m. Then the sum over S of
1^(a_1) 2^(a_2) … n^(a_n) equals
C(n,n) n^m - C(n,n-1) (n-1)^m + … + (-1)^(n-2) C(n,2) 2^m + (-1)^(n-1) C(n,1).
In the formula the sequence index i runs over 0, …, n-1, so that a i is a_(i+1). The right side
is written term by term: term number j (from 0 to n-1) is (-1)^j C(n, n-j) (n-j)^m. -/
theorem tst2010_p8 (m n : ℕ) (hn : 0 < n) (hmn : n ≤ m) :
    ∑ᶠ a ∈ {a : Fin n → ℕ | (∀ i, 0 < a i) ∧ ∑ i, a i = m}, ∏ i : Fin n, ((i : ℕ) + 1 : ℤ) ^ a i =
      ∑ j ∈ range n, (-1 : ℤ) ^ j * n.choose (n - j) * ((n - j : ℕ) : ℤ) ^ m := by
  have e : {a : Fin n → ℕ | (∀ i, 0 < a i) ∧ ∑ i, a i = m} = (seqs n m : Set (Fin n → ℕ)) := by
    ext a; simp only [Set.mem_ofPred_eq, mem_coe, mem_seqs]
  rw [e, finsum_mem_coe_finset]
  refine (lhs_eq_rhs m n).trans ?_
  unfold rhs
  rw [← sum_range_reflect, sum_range_succ]
  have hm : m ≠ 0 := by omega
  have z : n + 1 - 1 - n = 0 := by omega
  rw [z, Nat.cast_zero, zero_pow hm, mul_zero, add_zero]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have h1 : n + 1 - 1 - j = n - j := by omega
  rw [h1]
  have h2 : n + (n - j) = j + 2 * (n - j) := by omega
  rw [h2, pow_add, pow_mul]
  norm_num

#print axioms tst2010_p8
