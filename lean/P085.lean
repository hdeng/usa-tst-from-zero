import Mathlib

open Finset

section
variable {I : Type*} [Fintype I] [DecidableEq I] (a b : I → ℕ)

/-- The cost of dish v: the number of people who ordered it. -/
def cost (v : ℕ) : ℕ := #(univ.filter fun i => a i = v ∨ b i = v)

lemma top_set (c : ℕ → ℕ) (W : Finset ℕ) : ∀ n, n ≤ #W →
    ∃ M ⊆ W, #M = n ∧ ∀ v ∈ M, ∀ u ∈ W \ M, c u ≤ c v := by
  intro n
  induction n with
  | zero => intro _; exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨M, h1, h2, h3⟩ := ih (by omega)
    have hne : (W \ M).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset h1]; omega
    obtain ⟨x, hx, hmax⟩ := exists_max_image (W \ M) c hne
    have hx' := mem_sdiff.mp hx
    refine ⟨insert x M, insert_subset hx'.1 h1, by rw [card_insert_of_notMem hx'.2, h2], ?_⟩
    intro v hv u hu
    have hu' : u ∈ W \ M := by
      rw [mem_sdiff] at hu ⊢
      exact ⟨hu.1, fun h => hu.2 (mem_insert_of_mem h)⟩
    rcases mem_insert.mp hv with rfl | hv
    · exact hmax u hu'
    · exact h3 v hv u hu'

variable (hab : ∀ i, a i ≠ b i)
  (hinj : ∀ i j, (a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j) → i = j)
include hab

lemma cost_sum (M : Finset ℕ) : ∑ v ∈ M, cost a b v =
    ∑ i, ((if a i ∈ M then 1 else 0) + if b i ∈ M then 1 else 0) := by
  have h : ∀ v, cost a b v = ∑ i, ((if a i = v then 1 else 0) + if b i = v then 1 else 0) := by
    intro v
    unfold cost
    rw [card_filter]
    refine sum_congr rfl fun i _ => ?_
    have := hab i
    by_cases h1 : a i = v <;> by_cases h2 : b i = v
    · exact absurd (h1.trans h2.symm) this
    all_goals simp [h1, h2]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]

include hinj

/-- The upper bound. -/
lemma upper (hI : Fintype.card I = 2017) :
    ∑ i, min (cost a b (a i)) (cost a b (b i)) ≤ 127009 := by
  classical
  let c := cost a b
  let W : Finset ℕ := univ.image a ∪ univ.image b ∪ range 64
  have haW : ∀ i, a i ∈ W := fun i => by simp [W]
  have hbW : ∀ i, b i ∈ W := fun i => by simp [W]
  have hW64 : 64 ≤ #W := by
    have : #(range 64) ≤ #W := card_le_card subset_union_right
    rwa [card_range] at this
  obtain ⟨M, hMW, hM, htop⟩ := top_set c W 64 hW64
  let main := univ.filter fun i => a i ∈ M ∧ b i ∈ M
  let side := univ.filter fun i => ¬ (a i ∈ M ∧ b i ∈ M)
  have hmem_main : ∀ i, i ∈ main ↔ a i ∈ M ∧ b i ∈ M := fun i => by simp [main]
  have hmem_side : ∀ i, i ∈ side ↔ ¬ (a i ∈ M ∧ b i ∈ M) := fun i => by simp [side]
  have hms : #main + #side = 2017 := by
    rw [← hI, ← card_univ]; exact card_filter_add_card_filter_not _
  obtain ⟨t, ht⟩ : ∃ t, t = #side := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ v ∈ M, c v := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ v ∈ W \ M, c v := ⟨_, rfl⟩
  have hDL : D + L = 4034 := by
    have h1 : L + D = ∑ v ∈ W, c v := by rw [hL, hD]; exact sum_sdiff hMW
    have h2 := cost_sum a b hab W
    simp only [haW, hbW, ite_true, sum_const, card_univ, hI] at h2
    have : ∑ v ∈ W, c v = 4034 := h2
    omega
  have htL : t ≤ L := by
    have h2 := cost_sum a b hab (W \ M)
    have : #side ≤ ∑ i, ((if a i ∈ W \ M then 1 else 0) + if b i ∈ W \ M then 1 else 0) := by
      rw [card_filter]
      refine sum_le_sum fun i _ => ?_
      by_cases h1 : a i ∈ M <;> by_cases h3 : b i ∈ M <;> simp [h1, h3, haW, hbW]
    rw [ht, hL]
    exact this.trans_eq h2.symm
  -- the largest cost of a side dish
  obtain ⟨q, hq⟩ : ∃ q, q = (W \ M).sup c := ⟨_, rfl⟩
  have hq1 : ∀ u, u ∉ M → c u ≤ q := by
    intro u hu
    by_cases h : u ∈ W
    · rw [hq]; exact le_sup (mem_sdiff.mpr ⟨h, hu⟩)
    · have : c u = 0 := by
        simp only [c, cost, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies]
        rintro i (rfl | rfl)
        · exact h (haW i)
        · exact h (hbW i)
      omega
  have hq2 : ∀ v ∈ M, q ≤ c v := fun v hv => by
    rw [hq]; exact Finset.sup_le fun u hu => htop v hv u hu
  have hqL : q ≤ L := by
    rw [hq, hL]
    exact Finset.sup_le fun u hu => single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hu
  -- ordered pairs of main dishes, used and unused
  let P : ℕ × ℕ → Prop := fun p => ∃ i, (a i = p.1 ∧ b i = p.2) ∨ (a i = p.2 ∧ b i = p.1)
  let used := M.offDiag.filter P
  let free := M.offDiag.filter fun p => ¬ P p
  have hused : used = main.image (fun i => (a i, b i)) ∪ main.image (fun i => (b i, a i)) := by
    ext ⟨x, y⟩
    simp only [used, mem_filter, mem_offDiag, mem_union, mem_image, hmem_main, Prod.mk.injEq, P]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨i, ⟨h1, h2⟩, rfl, rfl⟩
      · exact Or.inr ⟨i, ⟨h2, h1⟩, rfl, rfl⟩
    · rintro (⟨i, ⟨h1, h2⟩, rfl, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl, rfl⟩)
      · exact ⟨⟨h1, h2, hab i⟩, i, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨h2, h1, (hab i).symm⟩, i, Or.inr ⟨rfl, rfl⟩⟩
  have husum : ∀ f : ℕ × ℕ → ℕ, (∀ x y, f (x, y) = f (y, x)) →
      ∑ p ∈ used, f p = 2 * ∑ i ∈ main, f (a i, b i) := by
    intro f hf
    rw [hused, sum_union, sum_image, sum_image, two_mul]
    · congr 1
      exact sum_congr rfl fun i _ => hf _ _
    · intro i _ j _ h
      have := Prod.mk.inj h
      exact hinj i j (Or.inl ⟨this.2, this.1⟩)
    · intro i _ j _ h
      exact hinj i j (Or.inl (Prod.mk.inj h))
    · rw [disjoint_left]
      intro p h1 h2
      obtain ⟨i, -, rfl⟩ := mem_image.mp h1
      obtain ⟨j, -, h⟩ := mem_image.mp h2
      have h' := Prod.mk.inj h
      have := hinj i j (Or.inr ⟨h'.1.symm, h'.2.symm⟩)
      subst this
      exact hab i h'.1.symm
  have hfree : #free + 2 * #main = 4032 := by
    have h1 := card_filter_add_card_filter_not (s := M.offDiag) P
    have h2 := husum (fun _ => 1) (fun _ _ => rfl)
    simp only [sum_const, smul_eq_mul, mul_one] at h2
    rw [offDiag_card, hM] at h1
    have h1' : #used + #free = 4032 := h1
    omega
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i ∈ main, (c (a i) + c (b i)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = ∑ p ∈ free, (c p.1 + c p.2) := ⟨_, rfl⟩
  have hXU : 2 * X + U = 126 * D := by
    have h1 := sum_filter_add_sum_filter_not M.offDiag P (fun p => c p.1 + c p.2)
    have h2 := husum (fun p => c p.1 + c p.2) (fun _ _ => add_comm _ _)
    have h3 : ∑ p ∈ M.offDiag, (c p.1 + c p.2) + ∑ v ∈ M, (c v + c v) = 128 * D := by
      have e1 : ∑ v ∈ M, (c v + c v) = ∑ p ∈ M.diag, (c p.1 + c p.2) := by
        rw [sum_diag]
      rw [e1, add_comm, ← sum_union (disjoint_diag_offDiag M), diag_union_offDiag, sum_product]
      simp only [sum_add_distrib, sum_const, hM, smul_eq_mul, ← mul_sum, ← hD]
      ring
    have h4 : ∑ v ∈ M, (c v + c v) = D + D := by rw [sum_add_distrib, ← hD]
    rw [h4] at h3
    have h1' : ∑ p ∈ used, (c p.1 + c p.2) + U = ∑ p ∈ M.offDiag, (c p.1 + c p.2) := by
      rw [hU]; exact h1
    rw [h2, ← hX] at h1'
    omega
  -- the total
  have hS : ∑ i, min (c (a i)) (c (b i)) =
      ∑ i ∈ main, min (c (a i)) (c (b i)) + ∑ i ∈ side, min (c (a i)) (c (b i)) :=
    (sum_filter_add_sum_filter_not univ _ _).symm
  have hside : ∑ i ∈ side, min (c (a i)) (c (b i)) ≤ t * q := by
    rw [ht, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    rw [hmem_side] at hi
    by_cases h : a i ∈ M
    · exact (min_le_right _ _).trans (hq1 _ fun h' => hi ⟨h, h'⟩)
    · exact (min_le_left _ _).trans (hq1 _ h)
  have hmain : 2 * ∑ i ∈ main, min (c (a i)) (c (b i)) ≤ X := by
    rw [hX, mul_sum]
    exact sum_le_sum fun i _ => by omega
  have hUq : #free * (2 * q) ≤ U := by
    rw [hU, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun p hp => ?_
    have := mem_offDiag.mp (mem_filter.mp hp).1
    have := hq2 _ this.1
    have := hq2 p.2 (by tauto)
    omega
  -- degrees inside the main dishes
  have hdeg : ∀ v ∈ M, #(main.filter fun i => a i = v ∨ b i = v) +
      #(free.filter fun p => p.1 = v) = 63 := by
    intro v hv
    have h1 := card_filter_add_card_filter_not (s := M.erase v) (fun w => P (v, w))
    rw [card_erase_of_mem hv, hM] at h1
    have hmv : #(main.filter fun i => a i = v ∨ b i = v) = #((M.erase v).filter fun w => P (v, w)) := by
      refine card_bij (fun i _ => if a i = v then b i else a i) ?_ ?_ ?_
      · intro i hi
        rw [mem_filter, hmem_main] at hi
        rw [mem_filter, mem_erase]
        obtain ⟨⟨m1, m2⟩, h | h⟩ := hi
        · rw [ite_eq_left h]
          exact ⟨⟨fun e => hab i (h.trans e.symm), m2⟩, i, Or.inl ⟨h, rfl⟩⟩
        · have hne : a i ≠ v := fun e => hab i (e.trans h.symm)
          rw [ite_eq_right hne]
          exact ⟨⟨hne, m1⟩, i, Or.inr ⟨rfl, h⟩⟩
      · intro i hi j hj e
        rw [mem_filter] at hi hj
        apply hinj
        by_cases h : a i = v <;> by_cases h' : a j = v
        · rw [ite_eq_left h, ite_eq_left h'] at e; exact Or.inl ⟨h.trans h'.symm, e⟩
        · rw [ite_eq_left h, ite_eq_right h'] at e
          exact Or.inr ⟨h.trans (hj.2.resolve_left h').symm, e⟩
        · rw [ite_eq_right h, ite_eq_left h'] at e
          exact Or.inr ⟨e, (hi.2.resolve_left h).trans h'.symm⟩
        · rw [ite_eq_right h, ite_eq_right h'] at e
          exact Or.inl ⟨e, (hi.2.resolve_left h).trans (hj.2.resolve_left h').symm⟩
      · intro w hw
        rw [mem_filter, mem_erase] at hw
        obtain ⟨⟨h1, h2⟩, i, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := hw
        · refine ⟨i, ?_, by rw [ite_eq_left h3]; exact h4⟩
          rw [mem_filter, hmem_main, h3, h4]; exact ⟨⟨hv, h2⟩, Or.inl rfl⟩
        · refine ⟨i, ?_, ?_⟩
          · rw [mem_filter, hmem_main, h3, h4]; exact ⟨⟨h2, hv⟩, Or.inr rfl⟩
          · rw [ite_eq_right (by rw [h3]; exact h1)]; exact h3
    have h3 : #(free.filter fun p => p.1 = v) = #((M.erase v).filter fun w => ¬ P (v, w)) := by
      refine card_nbij' (fun p => p.2) (fun w => (v, w)) ?_ ?_ ?_ ?_
      · rintro ⟨x, y⟩ h
        rw [mem_coe, mem_filter, mem_filter, mem_offDiag] at h
        obtain ⟨⟨⟨k1, k2, k3⟩, k4⟩, k5⟩ := h
        simp only at k1 k2 k3 k5
        rw [k5] at k3 k4
        rw [mem_coe, mem_filter, mem_erase]; exact ⟨⟨k3.symm, k2⟩, k4⟩
      · intro y h
        rw [mem_coe, mem_filter, mem_erase] at h
        rw [mem_coe, mem_filter, mem_filter, mem_offDiag]
        exact ⟨⟨⟨hv, h.1.2, h.1.1.symm⟩, h.2⟩, rfl⟩
      · rintro ⟨x, y⟩ h
        rw [mem_coe, mem_filter] at h
        have := h.2
        simp only at this
        rw [this]
      · intro y _; rfl
    omega
  have hcost : ∀ v, c v = #(main.filter fun i => a i = v ∨ b i = v) +
      #(side.filter fun i => a i = v ∨ b i = v) := by
    intro v
    have := card_filter_add_card_filter_not (s := univ.filter fun i => a i = v ∨ b i = v)
      (fun i => a i ∈ M ∧ b i ∈ M)
    simp only [c, cost, main, side]
    rw [← this, filter_filter, filter_filter, filter_filter, filter_filter]
    congr 2 <;> ext i <;> simp only [mem_filter] <;> tauto
  have ht1 : 1 ≤ t := by omega
  rcases Nat.lt_or_ge 1 t with ht2 | ht2
  · -- at least two lines with a side end
    have hfr : #free = 2 * t - 2 := by omega
    rw [hfr] at hUq
    have key : 4 * t * q ≤ U + 4 * q := by
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have e : (2 * (s + 1) - 2) * (2 * q) = 4 * (s * q) := by
        rw [show 2 * (s + 1) - 2 = 2 * s by omega]; ring
      rw [e] at hUq
      have e' : 4 * (s + 1) * q = 4 * (s * q) + 4 * q := by ring
      omega
    have e4 : 4 * (t * q) = 4 * t * q := by ring
    by_cases hL3 : 3 ≤ L ∨ q ≤ 1
    · change ∑ i, min (c (a i)) (c (b i)) ≤ 127009
      omega
    · -- one side dish with two lines
      have hL2 : L = 2 := by omega
      have ht3 : t = 2 := by omega
      have hq3 : q = 2 := by omega
      have hfr2 : #free = 2 := by omega
      have h62 : ∀ v ∈ M, 62 ≤ c v := by
        intro v hv
        have h1 := hdeg v hv
        have h2 := hcost v
        have h3 : #(free.filter fun p => p.1 = v) ≤ 1 := by
          by_contra hgt
          have hsub : free.filter (fun p => p.1 = v) = free :=
            eq_of_subset_of_card_le (filter_subset _ _) (by omega)
          obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < #free)
          have hp' := mem_filter.mp hp
          have hpo := mem_offDiag.mp hp'.1
          have hsw : (p.2, p.1) ∈ free := by
            rw [mem_filter, mem_offDiag]
            refine ⟨⟨hpo.2.1, hpo.1, hpo.2.2.symm⟩, ?_⟩
            rintro ⟨i, h | h⟩
            · exact hp'.2 ⟨i, Or.inr h⟩
            · exact hp'.2 ⟨i, Or.inl h⟩
          rw [← hsub, mem_filter] at hp hsw
          exact hpo.2.2 (hp.2.trans hsw.2.symm)
        omega
      have hU2 : 2 * 124 ≤ U := by
        rw [hU, ← hfr2, ← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun p hp => ?_
        have := mem_offDiag.mp (mem_filter.mp hp).1
        have := h62 _ this.1
        have := h62 p.2 (by tauto)
        omega
      subst ht3; subst hq3
      change ∑ i, min (c (a i)) (c (b i)) ≤ 127009
      omega
  · -- exactly one line with a side end
    have ht3 : #side = 1 := by omega
    obtain ⟨s, hs⟩ := card_eq_one.mp ht3
    have h63 : ∑ i ∈ main, min (c (a i)) (c (b i)) ≤ #main * 63 := by
      rw [← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun i hi => ?_
      have hi' := (hmem_main i).mp hi
      by_contra hgt
      have pos : ∀ v ∈ M, 63 < c v → a s = v ∨ b s = v := by
        intro v hv h
        have h1 := hdeg v hv
        have h2 := hcost v
        obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < #(side.filter fun i => a i = v ∨ b i = v))
        rw [mem_filter, hs, mem_singleton] at hj
        rw [← hj.1]; exact hj.2
      have h1 := pos _ hi'.1 (by omega)
      have h2 := pos _ hi'.2 (by omega)
      have hsi : s = i := by
        apply hinj
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.symm.trans h2) (hab i)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact absurd (h1.symm.trans h2) (hab i)
      have : s ∈ side := by rw [hs]; exact mem_singleton_self s
      rw [hsi, hmem_side] at this
      exact this hi'
    have h1 : ∑ i ∈ side, min (c (a i)) (c (b i)) ≤ 1 := by
      rw [hs, sum_singleton]
      have : ∀ u, u ∉ M → c u ≤ 1 := by
        intro u hu
        rw [hcost u]
        have : main.filter (fun i => a i = u ∨ b i = u) = ∅ := by
          rw [filter_eq_empty_iff]
          intro i hi
          have := (hmem_main i).mp hi
          rintro (rfl | rfl)
          · exact hu this.1
          · exact hu this.2
        rw [this, card_empty, zero_add]
        exact (card_filter_le _ _).trans ht3.le
      have hs' : s ∈ side := by rw [hs]; exact mem_singleton_self s
      rw [hmem_side] at hs'
      by_cases h : a s ∈ M
      · exact (min_le_right _ _).trans (this _ fun h' => hs' ⟨h, h'⟩)
      · exact (min_le_left _ _).trans (this _ h)
    change ∑ i, min (c (a i)) (c (b i)) ≤ 127009
    omega
end

/-- The example: all pairs among the dishes 0, …, 63, and the pair of 0 with a new dish 64. -/
def orders : Finset (ℕ × ℕ) :=
  (range 64 ×ˢ range 65).filter fun p => p.1 < p.2 ∧ (p.2 < 64 ∨ p.1 = 0)

lemma orders_lt : ∀ p ∈ orders, p.1 < p.2 := by decide +kernel

lemma orders_range : ∀ p ∈ orders, p.1 ∈ range 65 ∧ p.2 ∈ range 65 := by decide +kernel

lemma orders_val : ∀ v ∈ range 65, #(orders.filter fun r => r.1 = v ∨ r.2 = v) =
    if v = 0 then 64 else if v < 64 then 63 else 1 := by decide +kernel

set_option maxRecDepth 100000 in
lemma orders_total : ∑ p ∈ orders, min #(orders.filter fun r => r.1 = p.1 ∨ r.2 = p.1)
    #(orders.filter fun r => r.1 = p.2 ∨ r.2 = p.2) = 127009 := by
  have h : ∑ p ∈ orders, min #(orders.filter fun r => r.1 = p.1 ∨ r.2 = p.1)
      #(orders.filter fun r => r.1 = p.2 ∨ r.2 = p.2) =
      ∑ p ∈ orders, min (if p.1 = 0 then 64 else if p.1 < 64 then 63 else 1)
        (if p.2 = 0 then 64 else if p.2 < 64 then 63 else 1) :=
    sum_congr rfl fun p hp =>
      congrArg₂ min (orders_val p.1 (orders_range p hp).1) (orders_val p.2 (orders_range p hp).2)
  rw [h]
  decide +kernel

set_option maxRecDepth 100000 in
/-- USA TST 2018 Problem 3. Mathematician i (one of 2017) orders the two different entrées a i and
b i; entrées are named by natural numbers, so there may be any number of them. No two mathematicians
order the same pair. The cost of an entrée is the number of mathematicians who ordered it, and the
university pays for each mathematician the smaller of the two costs. The maximum of the total
is 127009. -/
theorem tst2018_p3 :
    IsGreatest {S : ℕ | ∃ a b : Fin 2017 → ℕ, (∀ i, a i ≠ b i) ∧
      (∀ i j, i ≠ j → ({a i, b i} : Set ℕ) ≠ {a j, b j}) ∧
      S = ∑ i, min {j | a j = a i ∨ b j = a i}.ncard {j | a j = b i ∨ b j = b i}.ncard} 127009 := by
  have hset : ∀ (a b : Fin 2017 → ℕ) v, {j | a j = v ∨ b j = v}.ncard = cost a b v := by
    intro a b v
    unfold cost
    rw [← Set.ncard_coe_finset]
    congr 1
    ext j; simp
  have hpair : ∀ x y z w : ℕ, ({x, y} : Set ℕ) = {z, w} ↔ (x = z ∧ y = w) ∨ (x = w ∧ y = z) :=
    fun x y z w => Set.pair_eq_pair_iff
  constructor
  · have hcard : Fintype.card orders = 2017 := by rw [Fintype.card_coe]; decide +kernel
    let e : Fin 2017 ≃ orders := (Fintype.equivFinOfCardEq hcard).symm
    have hlt : ∀ i, (e i).1.1 < (e i).1.2 := fun i => orders_lt _ (e i).2
    refine ⟨fun i => (e i).1.1, fun i => (e i).1.2, fun i => (hlt i).ne, ?_, ?_⟩
    · intro i j hij h
      rw [hpair] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hij (e.injective (Subtype.ext (Prod.ext h1 h2)))
      · have h3 := hlt i
        have h4 := hlt j
        beta_reduce at h1 h2
        omega
    · simp only [hset]
      have hc : ∀ v, cost (fun i => (e i).1.1) (fun i => (e i).1.2) v =
          #(orders.filter fun p => p.1 = v ∨ p.2 = v) := by
        intro v
        unfold cost
        rw [card_filter, card_filter, ← sum_coe_sort orders]
        exact Equiv.sum_comp e (fun p : orders => if p.1.1 = v ∨ p.1.2 = v then 1 else 0)
      simp only [hc]
      have h1 := Equiv.sum_comp e (fun p : orders => min #(orders.filter fun r => r.1 = p.1.1 ∨ r.2 = p.1.1)
        #(orders.filter fun r => r.1 = p.1.2 ∨ r.2 = p.1.2))
      rw [h1, sum_coe_sort orders (fun p => min #(orders.filter fun r => r.1 = p.1 ∨ r.2 = p.1)
        #(orders.filter fun r => r.1 = p.2 ∨ r.2 = p.2))]
      exact orders_total.symm
  · intro S hS
    obtain ⟨a, b, h1, h2, h3⟩ := hS
    rw [h3]
    simp only [hset]
    refine upper a b h1 (fun i j h => ?_) (Fintype.card_fin _)
    by_contra hij
    exact h2 i j hij ((hpair _ _ _ _).mpr h)

#print axioms tst2018_p3
