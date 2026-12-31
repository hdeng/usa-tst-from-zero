import Mathlib

open Finset

section
variable {n : ℕ}

/-- The column (counted from 0) of the zero number i (counted from 0) in row k. `Nat.nth p i` is
the number i, counted from 0, among the natural numbers with property p. -/
noncomputable def zeroCol (C : Fin n → Fin (2 * n) → Fin 2) (k i : Fin n) : ℕ :=
  Nat.nth (fun c => ∃ h : c < 2 * n, C k ⟨c, h⟩ = 0) i

/-- The set F: every row has n zeros (so also n ones), and the i-th zeros of the rows do not move
to the right from one row to a later row. -/
def InF (C : Fin n → Fin (2 * n) → Fin 2) : Prop :=
  (∀ k, #(univ.filter fun c => C k c = 0) = n) ∧ ∀ k l i, k ≤ l → zeroCol C l i ≤ zeroCol C k i

open Classical in
/-- The table f(C). With rows, zeros and columns counted from 0, row k has its ones in the columns
a (n-1-j) k - k + j for j = 0, …, n-1. -/
noncomputable def next (C : Fin n → Fin (2 * n) → Fin 2) : Fin n → Fin (2 * n) → Fin 2 := fun k c =>
  if ∃ j : Fin n, ((c : ℕ) : ℤ) = zeroCol C (Fin.rev j) k - (k : ℕ) + (j : ℕ) then 1 else 0

/-- Heights: numbers from 0 to n that grow along rows and fall along columns. -/
def Pile (b : Fin n → Fin n → ℕ) : Prop :=
  (∀ k i, b k i ≤ n) ∧ (∀ k i j, i ≤ j → b k i ≤ b k j) ∧ ∀ k l i, k ≤ l → b l i ≤ b k i

/-- The table with heights b: the zeros of row k stand in the columns b k i + i. -/
def Has (C : Fin n → Fin (2 * n) → Fin 2) (b : Fin n → Fin n → ℕ) : Prop :=
  Pile b ∧ ∀ k c, C k c = 0 ↔ ∃ i : Fin n, (c : ℕ) = b k i + i

/-- The zero number i of a row with zeros in the columns b i + i. -/
lemma nth_zero (r : Fin (2 * n) → Fin 2) (b : Fin n → ℕ) (h1 : ∀ i, b i ≤ n)
    (h2 : ∀ i j, i ≤ j → b i ≤ b j) (h3 : ∀ c, r c = 0 ↔ ∃ i : Fin n, (c : ℕ) = b i + i) (i : Fin n) :
    Nat.nth (fun c => ∃ h : c < 2 * n, r ⟨c, h⟩ = 0) i = b i + i := by
  classical
  have hlt : ∀ j : Fin n, b j + j < 2 * n := fun j => by have := h1 j; omega
  have hp : ∀ c, (∃ h : c < 2 * n, r ⟨c, h⟩ = 0) ↔ ∃ j : Fin n, c = b j + j := by
    intro c
    constructor
    · rintro ⟨h, h'⟩; exact (h3 _).mp h'
    · rintro ⟨j, rfl⟩; exact ⟨hlt j, (h3 _).mpr ⟨j, rfl⟩⟩
  simp only [hp]
  have hc : Nat.count (fun c => ∃ j : Fin n, c = b j + j) (b i + i) = i := by
    rw [Nat.count_eq_card_filter_range]
    have : (range (b i + i)).filter (fun c => ∃ j : Fin n, c = b j + j) =
        (Iio i).image fun j : Fin n => b j + j := by
      ext c
      simp only [mem_filter, mem_range, mem_image, mem_Iio]
      constructor
      · rintro ⟨h, j, rfl⟩
        refine ⟨j, ?_, rfl⟩
        by_contra hij
        rw [not_lt] at hij
        have := h2 i j hij
        have : (i : ℕ) ≤ j := hij
        omega
      · rintro ⟨j, hj, rfl⟩
        have := h2 j i hj.le
        have : (j : ℕ) < i := hj
        exact ⟨by omega, j, rfl⟩
    rw [this, card_image_of_injective, Fin.card_Iio]
    intro x y hxy
    beta_reduce at hxy
    rcases le_total x y with h | h
    · have := h2 x y h
      have : (x : ℕ) ≤ y := h
      exact Fin.ext (by omega)
    · have := h2 y x h
      have : (y : ℕ) ≤ x := h
      exact Fin.ext (by omega)
  have := Nat.nth_count (p := fun c => ∃ j : Fin n, c = b j + j) (n := b i + i) ⟨i, rfl⟩
  rwa [hc] at this

lemma Has.zeroCol {C : Fin n → Fin (2 * n) → Fin 2} {b : Fin n → Fin n → ℕ} (h : Has C b)
    (k i : Fin n) : zeroCol C k i = b k i + i :=
  nth_zero (C k) (b k) (h.1.1 k) (h.1.2.1 k) (h.2 k) i

lemma Has.inj {C C' : Fin n → Fin (2 * n) → Fin 2} {b : Fin n → Fin n → ℕ} (h : Has C b)
    (h' : Has C' b) : C = C' := by
  funext k c
  have := (h.2 k c).trans (h'.2 k c).symm
  revert this
  generalize C k c = x
  generalize C' k c = y
  revert x y
  decide

lemma Has.inF {C : Fin n → Fin (2 * n) → Fin 2} {b : Fin n → Fin n → ℕ} (h : Has C b) : InF C := by
  constructor
  · intro k
    have hlt : ∀ i : Fin n, b k i + i < 2 * n := fun i => by have := h.1.1 k i; omega
    have : univ.filter (fun c => C k c = 0) = univ.image fun i : Fin n => ⟨b k i + i, hlt i⟩ := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_image, h.2, Fin.ext_iff, eq_comm]
    rw [this, card_image_of_injective, card_univ, Fintype.card_fin]
    intro x y hxy
    have hxy := congrArg Fin.val hxy
    simp only at hxy
    rcases le_total x y with h' | h'
    · have := h.1.2.1 k x y h'
      have : (x : ℕ) ≤ y := h'
      exact Fin.ext (by omega)
    · have := h.1.2.1 k y x h'
      have : (y : ℕ) ≤ x := h'
      exact Fin.ext (by omega)
  · intro k l i hkl
    rw [h.zeroCol, h.zeroCol]
    have := h.1.2.2 k l i hkl
    omega

lemma InF.has {C : Fin n → Fin (2 * n) → Fin 2} (h : InF C) : ∃ b, Has C b := by
  let e : ∀ k, Fin n ↪o Fin (2 * n) := fun k => (univ.filter fun c => C k c = 0).orderEmbOfFin (h.1 k)
  have he : ∀ k c, C k c = 0 ↔ ∃ i, e k i = c := by
    intro k c
    have := range_orderEmbOfFin (univ.filter fun c => C k c = 0) (h.1 k)
    have h1 := Set.ext_iff.mp this c
    simp only [Set.mem_range, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h1
    exact h1.symm
  have hmono : ∀ k (i j : Fin n), i < j → (e k i : ℕ) < e k j := fun k i j hij =>
    (e k).strictMono hij
  -- distances
  have hd : ∀ k (d : ℕ) (i j : Fin n), (j : ℕ) = i + d → (e k i : ℕ) + d ≤ e k j := by
    intro k d
    induction d with
    | zero => intro i j hij; have e' : i = j := Fin.ext (by omega); subst e'; omega
    | succ d ih =>
      intro i j hij
      have h1 := ih i ⟨i + d, by omega⟩ rfl
      have h2 := hmono k ⟨i + d, by omega⟩ j (by rw [Fin.lt_def]; simp only; omega)
      omega
  have hge : ∀ k (i : Fin n), (i : ℕ) ≤ e k i := by
    intro k i
    have h0 := i.2
    have := hd k i (⟨0, by omega⟩ : Fin n) i (by simp)
    omega
  let b : Fin n → Fin n → ℕ := fun k i => e k i - i
  have hbe : ∀ k i, (e k i : ℕ) = b k i + i := fun k i => by
    have := hge k i; simp only [b]; omega
  have p1 : ∀ k i, b k i ≤ n := by
    intro k i
    have h0 := i.2
    have h1 := hd k (n - 1 - i) i ⟨n - 1, by omega⟩ (by simp only; omega)
    have h2 := (e k ⟨n - 1, by omega⟩).2
    have := hbe k i
    omega
  have p2 : ∀ k i j, i ≤ j → b k i ≤ b k j := by
    intro k i j hij
    have hij : (i : ℕ) ≤ j := hij
    have h1 := hd k (j - i) i j (by omega)
    have := hbe k i
    have := hbe k j
    omega
  have p3 : ∀ k c, C k c = 0 ↔ ∃ i : Fin n, (c : ℕ) = b k i + i := by
    intro k c
    rw [he]
    simp only [← hbe, Fin.ext_iff, eq_comm]
  refine ⟨b, ⟨p1, p2, fun k l i hkl => ?_⟩, p3⟩
  have h1 := h.2 k l i hkl
  have h2 := nth_zero (C k) (b k) (p1 k) (p2 k) (p3 k) i
  have h3 := nth_zero (C l) (b l) (p1 l) (p2 l) (p3 l) i
  unfold zeroCol at h1
  rw [h2, h3] at h1
  omega

/-- The heights of f(C). -/
def turnPile (b : Fin n → Fin n → ℕ) : Fin n → Fin n → ℕ := fun k i =>
  #(univ.filter fun j => b j k ≤ i)

/-- A place is filled in the new pile exactly when a certain place of the old pile is empty. -/
lemma filled (b : Fin n → Fin n → ℕ) (hb : Pile b) (k i h : Fin n) :
    (h : ℕ) < turnPile b k i ↔ ¬ (i : ℕ) < b (Fin.rev h) k := by
  unfold turnPile
  rw [not_lt]
  constructor
  · intro hlt
    by_contra hgt
    have : (univ.filter fun j => b j k ≤ i) ⊆ Ioi (Fin.rev h) := by
      intro j hj
      rw [mem_filter] at hj
      rw [mem_Ioi]
      by_contra hle
      have := hb.2.2 j (Fin.rev h) k (not_lt.mp hle)
      omega
    have := card_le_card this
    rw [Fin.card_Ioi, Fin.val_rev] at this
    omega
  · intro hle
    have : Ici (Fin.rev h) ⊆ univ.filter fun j => b j k ≤ i := by
      intro j hj
      rw [mem_Ici] at hj
      exact mem_filter.mpr ⟨mem_univ _, (hb.2.2 _ _ k hj).trans hle⟩
    have := card_le_card this
    rw [Fin.card_Ici, Fin.val_rev] at this
    omega

lemma turnPile_pile (b : Fin n → Fin n → ℕ) (hb : Pile b) : Pile (turnPile b) := by
  refine ⟨fun k i => ?_, fun k i j hij => ?_, fun k l i hkl => ?_⟩
  · exact (card_filter_le _ _).trans_eq (by simp)
  · refine card_le_card fun x hx => ?_
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans hij⟩
  · refine card_le_card fun x hx => ?_
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, (hb.2.1 x k l hkl).trans hx.2⟩

lemma Has.next {C : Fin n → Fin (2 * n) → Fin 2} {b : Fin n → Fin n → ℕ} (h : Has C b) :
    Has (next C) (turnPile b) := by
  have hp := turnPile_pile b h.1
  refine ⟨hp, fun k => ?_⟩
  -- ones of the new row
  have hone : ∀ c : Fin (2 * n), _root_.next C k c = 0 ↔
      ¬ ∃ j : Fin n, (c : ℕ) = b (Fin.rev j) k + j := by
    intro c
    have e : (∃ j : Fin n, ((c : ℕ) : ℤ) = _root_.zeroCol C (Fin.rev j) k - (k : ℕ) + (j : ℕ)) ↔
        ∃ j : Fin n, (c : ℕ) = b (Fin.rev j) k + j := by
      refine exists_congr fun j => ?_
      rw [h.zeroCol]; push_cast; omega
    unfold _root_.next
    by_cases hc : ∃ j : Fin n, (c : ℕ) = b (Fin.rev j) k + j
    · rw [ite_eq_left (e.mpr hc)]; simp [hc]
    · rw [ite_eq_right (fun h' => hc (e.mp h'))]; simp [hc]
  -- the two kinds of columns are different
  have hdis : ∀ i j : Fin n, turnPile b k i + i ≠ b (Fin.rev j) k + j := by
    intro i j e
    have := filled b h.1 k i j
    by_cases hc : (i : ℕ) < b (Fin.rev j) k
    · have : ¬ (j : ℕ) < turnPile b k i := fun h' => this.mp h' hc
      omega
    · have := this.mpr hc
      omega
  have inj1 : Function.Injective fun i : Fin n => turnPile b k i + (i : ℕ) := by
    intro x y hxy
    beta_reduce at hxy
    rcases le_total x y with h' | h'
    · have := hp.2.1 k x y h'
      have : (x : ℕ) ≤ y := h'
      exact Fin.ext (by omega)
    · have := hp.2.1 k y x h'
      have : (y : ℕ) ≤ x := h'
      exact Fin.ext (by omega)
  have inj2 : Function.Injective fun j : Fin n => b (Fin.rev j) k + (j : ℕ) := by
    intro x y hxy
    beta_reduce at hxy
    rcases le_total x y with h' | h'
    · have := h.1.2.2 (Fin.rev y) (Fin.rev x) k (Fin.rev_le_rev.mpr h')
      have : (x : ℕ) ≤ y := h'
      exact Fin.ext (by omega)
    · have := h.1.2.2 (Fin.rev x) (Fin.rev y) k (Fin.rev_le_rev.mpr h')
      have : (y : ℕ) ≤ x := h'
      exact Fin.ext (by omega)
  have hall : univ.image (fun i : Fin n => turnPile b k i + (i : ℕ)) ∪
      univ.image (fun j : Fin n => b (Fin.rev j) k + (j : ℕ)) = range (2 * n) := by
    apply eq_of_subset_of_card_le
    · intro c hc
      rw [mem_range]
      rcases mem_union.mp hc with hc | hc
      · obtain ⟨i, -, rfl⟩ := mem_image.mp hc
        have := hp.1 k i; omega
      · obtain ⟨i, -, rfl⟩ := mem_image.mp hc
        have := h.1.1 (Fin.rev i) k; omega
    · rw [card_union_of_disjoint, card_image_of_injective _ inj1, card_image_of_injective _ inj2,
        card_univ, Fintype.card_fin, card_range]
      · omega
      · rw [disjoint_left]
        intro c h1 h2
        obtain ⟨i, -, rfl⟩ := mem_image.mp h1
        obtain ⟨j, -, h3⟩ := mem_image.mp h2
        exact hdis i j h3.symm
  intro c
  rw [hone]
  have hc : (c : ℕ) ∈ range (2 * n) := mem_range.mpr c.2
  rw [← hall, mem_union, mem_image, mem_image] at hc
  constructor
  · intro h1
    rcases hc with ⟨i, -, hi⟩ | ⟨j, -, hj⟩
    · exact ⟨i, hi.symm⟩
    · exact absurd ⟨j, hj.symm⟩ h1
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    exact hdis i j (hi.symm.trans hj)

lemma turnPile_six (b : Fin n → Fin n → ℕ) (hb : Pile b) :
    turnPile (turnPile (turnPile (turnPile (turnPile (turnPile b))))) = b := by
  have h1 := turnPile_pile b hb
  have h2 := turnPile_pile _ h1
  have h3 := turnPile_pile _ h2
  have h4 := turnPile_pile _ h3
  have h5 := turnPile_pile _ h4
  have h6 := turnPile_pile _ h5
  have key : ∀ k i h : Fin n, (h : ℕ) <
      turnPile (turnPile (turnPile (turnPile (turnPile (turnPile b))))) k i ↔ (h : ℕ) < b k i := by
    intro k i h
    rw [filled _ h5, filled _ h4, filled _ h3, filled _ h2, filled _ h1, filled _ hb]
    simp only [Fin.rev_rev, not_not]
  funext k i
  have m1 := h6.1 k i
  have m2 := hb.1 k i
  apply le_antisymm
  · by_contra hlt
    have := (key k i ⟨b k i, by omega⟩).mp (by simp only; omega)
    simp only at this; omega
  · by_contra hlt
    have := (key k i ⟨turnPile (turnPile (turnPile (turnPile (turnPile (turnPile b))))) k i,
      by omega⟩).mpr (by simp only; omega)
    simp only at this; omega
end

/-- USA TST 2013 Problem 7. Tables with n rows and 2n columns and entries 0 or 1 are functions
`Fin n → Fin (2n) → Fin 2`; rows, columns and the zeros of a row are counted from 0 instead of 1.
`InF C` says that C belongs to F, and `next C` is f(C). Changing the count to start at 0 turns the
columns a_(n,k) - k + 1, …, a_(1,k) - k + n of the ones in row k into
a (n-1-j) k - k + j for j = 0, …, n-1. (a) f(C) is in F. (b) f(f(f(f(f(f(C)))))) = C. -/
theorem tst2013_p7 (n : ℕ) (C : Fin n → Fin (2 * n) → Fin 2) (hC : InF C) :
    InF (next C) ∧ next (next (next (next (next (next C))))) = C := by
  obtain ⟨b, hb⟩ := hC.has
  refine ⟨hb.next.inF, ?_⟩
  have h6 := hb.next.next.next.next.next.next
  rw [turnPile_six b hb.1] at h6
  exact h6.inj hb

#print axioms tst2013_p7
