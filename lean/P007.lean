import Mathlib

open Finset

/-- X can be split into two parts of equal weight, where coin i weighs 2i + 1. -/
def Spl (X : Finset ℕ) : Prop := ∃ A ⊆ X, 2 * ∑ i ∈ A, (2 * i + 1) = ∑ i ∈ X, (2 * i + 1)

lemma Spl.union {X Y : Finset ℕ} (hX : Spl X) (hY : Spl Y) (h : Disjoint X Y) : Spl (X ∪ Y) := by
  obtain ⟨A, hA, h1⟩ := hX
  obtain ⟨B, hB, h2⟩ := hY
  refine ⟨A ∪ B, union_subset_union hA hB, ?_⟩
  rw [sum_union h, sum_union (disjoint_of_subset_left hA (disjoint_of_subset_right hB h))]
  omega

/-- Four neighbors a, a+1, a+2, a+3 balance: outer two against inner two. -/
lemma spl_blocks (a j : ℕ) : Spl (Ico a (a + 4 * j)) := by
  induction j with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ j ih =>
    have e : Ico a (a + 4 * (j + 1)) = Ico a (a + 4 * j) ∪
        {a + 4 * j, a + 4 * j + 1, a + 4 * j + 2, a + 4 * j + 3} := by
      ext x; simp only [mem_Ico, mem_union, mem_insert, mem_singleton]; omega
    rw [e]
    refine ih.union ⟨{a + 4 * j, a + 4 * j + 3}, ?_, ?_⟩ ?_
    · intro x; simp only [mem_insert, mem_singleton]; omega
    · rw [sum_pair (by omega), sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
        sum_singleton]
      ring
    · rw [disjoint_left]; intro x; simp only [mem_Ico, mem_insert, mem_singleton]; omega

/-- Low part and high part with T inside the low part and U inside the high part. -/
lemma spl_mix (X Y T U : Finset ℕ) (h : Disjoint X Y) (hT : T ⊆ X) (hU : U ⊆ Y)
    (hs : 2 * (∑ i ∈ T, (2 * i + 1) + ∑ i ∈ U, (2 * i + 1)) =
      ∑ i ∈ X, (2 * i + 1) + ∑ i ∈ Y, (2 * i + 1)) : Spl (X ∪ Y) :=
  ⟨T ∪ U, union_subset_union hT hU, by
    rw [sum_union h, sum_union (disjoint_of_subset_left hT (disjoint_of_subset_right hU h)), hs]⟩

/-- For odd n ≥ 7 the weights 1, 3, …, 2n - 1 without any one of them split evenly. -/
lemma spl_all (n k : ℕ) (hn : 7 ≤ n) (hodd : n % 2 = 1) (hk : k < n) : Spl ((range n).erase k) := by
  have dis : ∀ X Y : Finset ℕ, (∀ x ∈ X, x ∉ Y) → Disjoint X Y := fun X Y h => disjoint_left.mpr
    fun {a} => h a
  by_cases hk4 : k < 4
  · have b7 : ∀ k < 4, Spl ((range 7).erase k) := by
      intro k hk
      interval_cases k
      · exact ⟨{5, 6}, by decide, by decide⟩
      · exact ⟨{6, 4, 0}, by decide, by decide⟩
      · exact ⟨{6, 4}, by decide, by decide⟩
      · exact ⟨{5, 4, 0}, by decide, by decide⟩
    have b9 : ∀ k < 4, Spl ((range 9).erase k) := by
      intro k hk
      interval_cases k
      · exact ⟨{8, 7, 2, 1}, by decide, by decide⟩
      · exact ⟨{8, 7, 3}, by decide, by decide⟩
      · exact ⟨{8, 6, 3, 0}, by decide, by decide⟩
      · exact ⟨{8, 7, 2}, by decide, by decide⟩
    have h4 : n % 4 = 3 ∨ n % 4 = 1 := by omega
    rcases h4 with h4 | h4
    · obtain ⟨j, rfl⟩ : ∃ j, n = 7 + 4 * j := ⟨(n - 7) / 4, by omega⟩
      have e : (range (7 + 4 * j)).erase k = (range 7).erase k ∪ Ico 7 (7 + 4 * j) := by
        ext x; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
      rw [e]
      exact (b7 k hk4).union (spl_blocks 7 j) (dis _ _ fun x => by
        simp only [mem_erase, mem_range, mem_Ico]; omega)
    · obtain ⟨j, rfl⟩ : ∃ j, n = 9 + 4 * j := ⟨(n - 9) / 4, by omega⟩
      have e : (range (9 + 4 * j)).erase k = (range 9).erase k ∪ Ico 9 (9 + 4 * j) := by
        ext x; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
      rw [e]
      exact (b9 k hk4).union (spl_blocks 9 j) (dis _ _ fun x => by
        simp only [mem_erase, mem_range, mem_Ico]; omega)
  · -- low core of 4 or 6 coins, coins next to the hole, and blocks of four
    have glue : ∀ (a i j r : ℕ) (Y : Finset ℕ), Spl (range a ∪ Y) →
        (∀ x, x ∈ Y ↔ a + 4 * i ≤ x ∧ x ≤ k + r ∧ x ≠ k) → a + 4 * i ≤ k → n = k + r + 1 + 4 * j →
        Spl ((range n).erase k) := by
      intro a i j r Y hY hm hak hnj
      have e : (range n).erase k = (range a ∪ Y) ∪
          (Ico a (a + 4 * i) ∪ Ico (k + r + 1) (k + r + 1 + 4 * j)) := by
        ext x; simp only [mem_erase, mem_range, mem_union, mem_Ico, hm]; omega
      rw [e]
      refine hY.union ((spl_blocks _ _).union (spl_blocks _ _) (dis _ _ fun x => ?_))
        (dis _ _ fun x => ?_)
      · simp only [mem_Ico]; omega
      · simp only [mem_Ico, mem_union, mem_range, hm]; omega
    have low : ∀ a, a = 4 ∨ a = 6 → ∃ T0 T6 T7 : Finset ℕ,
        T0 ⊆ range a ∧ T6 ⊆ range a ∧ T7 ⊆ range a ∧
        2 * ∑ i ∈ T0, (2 * i + 1) = ∑ i ∈ range a, (2 * i + 1) ∧
        2 * ∑ i ∈ T6, (2 * i + 1) + 4 = ∑ i ∈ range a, (2 * i + 1) ∧
        2 * ∑ i ∈ T7, (2 * i + 1) + 2 = ∑ i ∈ range a, (2 * i + 1) := by
      rintro a (rfl | rfl)
      · exact ⟨{0, 3}, {0, 2}, {3}, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨{3, 5}, {5, 2}, {5, 2, 0}, by decide, by decide, by decide, by decide, by decide,
          by decide⟩
    have hr : ∃ r j, r < 4 ∧ n = k + r + 1 + 4 * j :=
      ⟨(n - 1 - k) % 4, (n - 1 - k) / 4, by omega, by omega⟩
    obtain ⟨r, j, hr4, hnj⟩ := hr
    by_cases hkp : k % 2 = 0
    · have ha : ∃ a i, (a = 4 ∨ a = 6) ∧ k = a + 4 * i := by
        by_cases h : k % 4 = 0
        · exact ⟨4, (k - 4) / 4, Or.inl rfl, by omega⟩
        · exact ⟨6, (k - 6) / 4, Or.inr rfl, by omega⟩
      obtain ⟨a, i, ha, hki⟩ := ha
      obtain ⟨T0, T6, T7, s0, s6, s7, e0, e6, e7⟩ := low a ha
      have : r = 0 ∨ r = 2 := by omega
      rcases this with rfl | rfl
      · refine glue a i j 0 ∅ ?_ (by intro x; simp only [notMem_empty, false_iff]; omega) hki.ge hnj
        rw [union_empty]
        exact ⟨T0, s0, e0⟩
      · refine glue a i j 2 {k + 1, k + 2} ?_ (by
          intro x; simp only [mem_insert, mem_singleton]; omega) hki.ge hnj
        refine spl_mix _ _ T7 {k + 2} (dis _ _ fun x => by
          simp only [mem_range, mem_insert, mem_singleton]; omega) s7 (by simp) ?_
        rw [sum_singleton, sum_pair (by omega)]
        omega
    · have ha : ∃ a i, (a = 4 ∨ a = 6) ∧ k = a + 4 * i + 1 := by
        by_cases h : k % 4 = 1
        · exact ⟨4, (k - 4) / 4, Or.inl rfl, by omega⟩
        · exact ⟨6, (k - 6) / 4, Or.inr rfl, by omega⟩
      obtain ⟨a, i, ha, hki⟩ := ha
      obtain ⟨T0, T6, T7, s0, s6, s7, e0, e6, e7⟩ := low a ha
      obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
      have : r = 1 ∨ r = 3 := by omega
      rcases this with rfl | rfl
      · refine glue a i j 1 {c, c + 2} ?_ (by
          intro x; simp only [mem_insert, mem_singleton]; omega) (by omega) hnj
        refine spl_mix _ _ T6 {c + 2} (dis _ _ fun x => by
          simp only [mem_range, mem_insert, mem_singleton]; omega) s6 (by simp) ?_
        rw [sum_singleton, sum_pair (by omega)]
        omega
      · refine glue a i j 3 {c, c + 2, c + 3, c + 4} ?_ (by
          intro x; simp only [mem_insert, mem_singleton]; omega) (by omega) hnj
        refine spl_mix _ _ T7 {c + 2, c + 3} (dis _ _ fun x => by
          simp only [mem_range, mem_insert, mem_singleton]; omega) s7 (by
            intro x; simp only [mem_insert, mem_singleton]; omega) ?_
        rw [sum_pair (by omega), sum_insert (by simp), sum_insert (by simp), sum_pair (by omega)]
        omega

/-- After removing coin k, the rest splits into two nonempty groups of the same weight. -/
def EvenSplit {n : ℕ} (w : Fin n → ℤ) : Prop :=
  ∀ k : Fin n, ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    A ∪ B = univ.erase k ∧ ∑ i ∈ A, w i = ∑ i ∈ B, w i

/-- Halving: if the property holds for some positive weights, it holds for some odd ones. -/
lemma to_odd {n : ℕ} (hn : 0 < n) : ∀ (s : ℕ) (w : Fin n → ℤ), (∑ i, w i).toNat = s →
    Function.Injective w → (∀ i, 0 < w i) → EvenSplit w →
    ∃ v : Fin n → ℤ, Function.Injective v ∧ (∀ i, 0 < v i) ∧ EvenSplit v ∧ ∀ i, v i % 2 = 1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro w hs hinj hpos hb
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    have par : ∀ k, (∑ i, w i) % 2 = w k % 2 := by
      intro k
      obtain ⟨A, B, -, -, hd, hu, he⟩ := hb k
      have h1 := add_sum_erase univ w (mem_univ k)
      rw [← hu, sum_union hd] at h1
      omega
    by_cases h : (∑ i, w i) % 2 = 0
    · have hw : ∀ i, w i = 2 * (w i / 2) := fun i => by have := par i; omega
      have hsum : ∑ i, w i = 2 * ∑ i, w i / 2 := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => hw i
      have hp : 0 < ∑ i, w i := sum_pos (fun i _ => hpos i) hne
      refine ih (∑ i, w i / 2).toNat (by omega) (fun i => w i / 2) rfl (fun i j hij => hinj ?_)
        (fun i => by have := hw i; have := hpos i; omega) fun k => ?_
      · simp only at hij; rw [hw i, hw j, hij]
      · obtain ⟨A, B, h1, h2, hd, hu, he⟩ := hb k
        refine ⟨A, B, h1, h2, hd, hu, ?_⟩
        have e : ∀ C : Finset (Fin n), ∑ i ∈ C, w i = 2 * ∑ i ∈ C, w i / 2 := fun C => by
          rw [mul_sum]; exact sum_congr rfl fun i _ => hw i
        rw [e, e] at he
        exact mul_left_cancel₀ two_ne_zero he
    · exact ⟨w, hinj, hpos, hb, fun i => by have := par i; omega⟩

/-- The same as a choice of signs. -/
lemma signs {n : ℕ} (w : Fin n → ℤ) (hb : EvenSplit w) (k : Fin n) :
    ∃ e : Fin n → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∑ i, (if i = k then 0 else e i * w i) = 0 := by
  obtain ⟨A, B, -, -, hd, hu, he⟩ := hb k
  refine ⟨fun i => if i ∈ A then 1 else -1, fun i => by by_cases h : i ∈ A <;> simp [h], ?_⟩
  have h1 : ∑ i, (if i = k then 0 else (if i ∈ A then (1 : ℤ) else -1) * w i)
      = ∑ i ∈ univ.erase k, (if i ∈ A then (1 : ℤ) else -1) * w i := by
    rw [← add_sum_erase _ _ (mem_univ k)]
    simp only [ite_true, zero_add]
    exact sum_congr rfl fun i hi => by simp [ne_of_mem_erase hi]
  rw [h1, ← hu, sum_union hd]
  have h2 : ∑ i ∈ A, (if i ∈ A then (1 : ℤ) else -1) * w i = ∑ i ∈ A, w i :=
    sum_congr rfl fun i hi => by simp [hi]
  have h3 : ∑ i ∈ B, (if i ∈ A then (1 : ℤ) else -1) * w i = - ∑ i ∈ B, w i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by simp [disjoint_right.mp hd hi]
  rw [h2, h3, he]; ring

/-- Signs for the weights in increasing order. -/
lemma sorted_signs {n : ℕ} (w : Fin n → ℤ) (hinj : Function.Injective w) (hpos : ∀ i, 0 < w i)
    (hb : EvenSplit w) : ∃ v : Fin n → ℤ, StrictMono v ∧ (∀ i, 0 < v i) ∧
      ∀ k, ∃ e : Fin n → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧
        ∑ i, (if i = k then 0 else e i * v i) = 0 := by
  refine ⟨w ∘ Tuple.sort w, (Tuple.monotone_sort w).strictMono_of_injective
    (hinj.comp (Tuple.sort w).injective), fun i => hpos _, fun k => ?_⟩
  obtain ⟨e, h1, h2⟩ := signs w hb (Tuple.sort w k)
  refine ⟨e ∘ Tuple.sort w, fun i => h1 _, ?_⟩
  refine Eq.trans ?_ ((Equiv.sum_comp (Tuple.sort w) (fun i => if i = Tuple.sort w k then 0 else e i * w i)).trans h2)
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp, (Tuple.sort w).injective.eq_iff]

/-- USA TST 2008 Problem 1. There are n ≥ 1 coins with distinct positive integer weights such that,
whichever coin is removed, the others can be split into two groups of equal weight, exactly when
n is odd and n ≥ 7. Reading: weights of coins are positive, and both groups are nonempty (this
only matters for n = 1, where nothing is left to split). -/
theorem tst2008_p1 (n : ℕ) (hn : 0 < n) :
    (∃ w : Fin n → ℤ, Function.Injective w ∧ (∀ i, 0 < w i) ∧
      ∀ k : Fin n, ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
        A ∪ B = univ.erase k ∧ ∑ i ∈ A, w i = ∑ i ∈ B, w i) ↔ Odd n ∧ 7 ≤ n := by
  constructor
  · rintro ⟨w0, hinj0, hpos0, hb0⟩
    obtain ⟨w, hinj, hpos, hb, hodd⟩ := to_odd hn _ w0 rfl hinj0 hpos0 hb0
    have hno : n % 2 = 1 := by
      obtain ⟨A, B, -, -, hd, hu, he⟩ := hb ⟨0, hn⟩
      have h1 : ∀ C : Finset (Fin n), (∑ i ∈ C, w i) % 2 = (#C : ℤ) % 2 := by
        intro C
        rw [Finset.sum_int_mod, card_eq_sum_ones]
        simp only [hodd]
        push_cast; rfl
      have h2 := h1 (A ∪ B)
      rw [sum_union hd, he, hu, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h2
      omega
    refine ⟨Nat.odd_iff.mpr hno, ?_⟩
    by_contra hlt
    have : n = 1 ∨ n = 3 ∨ n = 5 := by omega
    obtain ⟨v, hv, vp, hs⟩ := sorted_signs w hinj hpos hb
    rcases this with rfl | rfl | rfl
    · obtain ⟨A, B, hA, -, -, hu, -⟩ := hb 0
      obtain ⟨x, hx⟩ := hA
      have : x ∈ A ∪ B := mem_union_left _ hx
      rw [hu, mem_erase] at this
      exact this.1 (Subsingleton.elim _ _)
    · obtain ⟨e, he, h⟩ := hs 0
      have a1 : v 1 < v 2 := hv (by decide)
      have a2 := vp 1
      simp [Fin.sum_univ_succ] at h
      rcases he 1 with h1 | h1 <;> rcases he 2 with h2 | h2 <;> rw [h1, h2] at h <;> omega
    · obtain ⟨e, he, h⟩ := hs 0
      obtain ⟨f, hf, g⟩ := hs 1
      have a0 : v 0 < v 1 := hv (by decide)
      have a1 : v 1 < v 2 := hv (by decide)
      have a2 : v 2 < v 3 := hv (by decide)
      have a3 : v 3 < v 4 := hv (by decide)
      have a4 := vp 0
      have k1 : v 4 = v 3 + v 2 + v 1 ∨ v 4 + v 1 = v 3 + v 2 := by
        simp [Fin.sum_univ_succ] at h
        rcases he 1 with h1 | h1 <;> rcases he 2 with h2 | h2 <;> rcases he 3 with h3 | h3 <;>
          rcases he 4 with h4 | h4 <;> rw [h1, h2, h3, h4] at h <;> omega
      have k2 : v 4 = v 3 + v 2 + v 0 ∨ v 4 + v 0 = v 3 + v 2 := by
        simp [Fin.sum_univ_succ] at g
        rcases hf 0 with h1 | h1 <;> rcases hf 2 with h2 | h2 <;> rcases hf 3 with h3 | h3 <;>
          rcases hf 4 with h4 | h4 <;> rw [h1, h2, h3, h4] at g <;> omega
      omega
  · rintro ⟨hodd, h7⟩
    refine ⟨fun i => 2 * (i : ℕ) + 1, fun i j h => Fin.ext (by simp only at h; omega),
      fun i => by positivity, fun k => ?_⟩
    obtain ⟨A, hA, hs⟩ := spl_all n k h7 (Nat.odd_iff.mp hodd) k.2
    have hsd := sum_sdiff hA (f := fun i => 2 * i + 1)
    have tr : ∀ C ⊆ range n, ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) ∈ C), (2 * ((i : ℕ) : ℤ) + 1)
        = ((∑ i ∈ C, (2 * i + 1) : ℕ) : ℤ) := by
      intro C hC
      rw [sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i ∈ C then 2 * (i : ℤ) + 1 else 0) n,
        ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hC]
      push_cast; rfl
    have hC : (range n).erase k \ A ⊆ range n := sdiff_subset.trans (erase_subset _ _)
    have hA' : A ⊆ range n := hA.trans (erase_subset _ _)
    have heq : ∑ i ∈ A, (2 * i + 1) = ∑ i ∈ (range n).erase k \ A, (2 * i + 1) := by omega
    have hpos : 0 < ∑ i ∈ (range n).erase (k : ℕ), (2 * i + 1) := by
      apply sum_pos (fun i _ => by omega)
      by_cases h : (k : ℕ) = 0
      · exact ⟨1, by rw [mem_erase, mem_range]; omega⟩
      · exact ⟨0, by rw [mem_erase, mem_range]; omega⟩
    have ne : ∀ C ⊆ range n, 0 < ∑ i ∈ C, (2 * i + 1) →
        (univ.filter (fun i : Fin n => (i : ℕ) ∈ C)).Nonempty := by
      intro C hC h
      obtain ⟨x, hx⟩ : C.Nonempty := by
        by_contra he
        rw [not_nonempty_iff_eq_empty] at he
        simp [he] at h
      exact ⟨⟨x, mem_range.mp (hC hx)⟩, by simpa using hx⟩
    refine ⟨univ.filter fun i => (i : ℕ) ∈ A, univ.filter fun i => (i : ℕ) ∈ (range n).erase k \ A,
      ne _ hA' (by omega), ne _ hC (by omega), ?_, ?_, ?_⟩
    · rw [disjoint_filter]
      intro i _ h1 h2
      exact (mem_sdiff.mp h2).2 h1
    · ext i
      have hi := i.2
      have := @hA (i : ℕ)
      simp only [mem_erase, mem_range] at this
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_sdiff, mem_erase, mem_range,
        and_true, ne_eq, Fin.ext_iff]
      tauto
    · rw [tr A hA', tr _ hC, heq]

#print axioms tst2008_p1
