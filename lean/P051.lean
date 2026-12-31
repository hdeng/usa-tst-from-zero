import Mathlib

open Finset

section count
variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] (c : V → V → L)

/-- The three pairs of T use three different languages. -/
def Mixed (T : Finset V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → y ≠ z → x ≠ z → c x y ≠ c y z

instance (T : Finset V) : Decidable (Mixed c T) := by unfold Mixed; infer_instance

/-- Corners, with the two ends in order. -/
def corners : Finset (V × V × V) :=
  univ.filter fun t => t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1 ∧ t.2.1 ≠ t.2.2 ∧ c t.1 t.2.1 = c t.1 t.2.2

/-- The number of members with whom v uses language l. -/
def deg (v : V) (l : L) : ℕ := #(univ.filter fun u => u ≠ v ∧ c v u = l)

lemma corners_card : #(corners c) + ∑ v, ∑ l, deg c v l = ∑ v, ∑ l, deg c v l ^ 2 := by
  have h1 : ∀ v : V, ∀ l, deg c v l ^ 2 = #((univ.filter fun u => u ≠ v ∧ c v u = l).offDiag) +
      deg c v l := by
    intro v l
    rw [offDiag_card, deg, sq]
    exact (Nat.sub_add_cancel (Nat.le_mul_self _)).symm
  simp only [h1, sum_add_distrib]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := fun t : V × V × V => t.1) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun v _ => ?_
  rw [card_eq_sum_card_fiberwise (f := fun t : V × V × V => c t.1 t.2.1) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun l _ => ?_
  refine card_nbij' (fun t => t.2) (fun p => (v, p)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, d⟩ h
    simp only [coe_filter, corners, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    obtain ⟨⟨⟨h1, h2, h3, h4⟩, rfl⟩, h5⟩ := h
    simp only [mem_coe, mem_offDiag, mem_filter, mem_univ, true_and]
    exact ⟨⟨h1, h5⟩, ⟨h2, h4 ▸ h5⟩, h3⟩
  · rintro ⟨b, d⟩ h
    simp only [mem_coe, mem_offDiag, mem_filter, mem_univ, true_and] at h
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
    simp only [coe_filter, corners, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, and_true]
    exact ⟨⟨h1, h3, h5, h2.trans h4.symm⟩, h2⟩
  · rintro ⟨a, b, d⟩ h
    simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at h
    simp [h.1.2]
  · intro p _; rfl

lemma deg_sum (v : V) : ∑ l, deg c v l = Fintype.card V - 1 := by
  have := card_eq_sum_card_fiberwise (s := univ.erase v) (f := fun u => c v u) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))
  rw [card_erase_of_mem (mem_univ v), card_univ] at this
  rw [this]
  refine sum_congr rfl fun l _ => ?_
  unfold deg
  congr 1
  ext u; simp

variable (hsymm : ∀ x y, c x y = c y x)
  (hno : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = c y z ∧ c y z = c x z))
include hsymm hno

/-- A triple that is not mixed has exactly one corner, counted twice because of the order. -/
lemma corners_two : #(corners c) =
    2 * #((powersetCard 3 (univ : Finset V)).filter fun T => ¬ Mixed c T) := by
  rw [card_eq_sum_card_fiberwise (f := fun t : V × V × V => ({t.1, t.2.1, t.2.2} : Finset V))
    (t := (powersetCard 3 (univ : Finset V)).filter fun T => ¬ Mixed c T)]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun T hT => ?_
    rw [mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨-, h3⟩, hm⟩ := hT
    unfold Mixed at hm
    push Not at hm
    obtain ⟨y, hy, x, hx, z, hz, hyx, hxz, hyz, he⟩ := hm
    -- x is the corner
    have hTe : T = {x, y, z} := by
      symm
      apply eq_of_subset_of_card_le
      · intro w; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
      · rw [h3, card_eq_three.mpr ⟨x, y, z, hyx.symm, hxz, hyz, rfl⟩]
    have e1 : c x y = c x z := by rw [hsymm x y]; exact he
    have n1 : c y x ≠ c y z := fun h => hno y x z hyx hxz hyz ⟨he, by rw [← he, h]⟩
    have n2 : c z x ≠ c z y := fun h => n1 (by rw [he, hsymm x z, h, hsymm])
    have : ((corners c).filter fun t => ({t.1, t.2.1, t.2.2} : Finset V) = T) =
        {(x, y, z), (x, z, y)} := by
      ext ⟨p, q, r⟩
      simp only [corners, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2, h3', h4⟩, h5⟩
        have hp : p ∈ T := by rw [← h5]; simp
        have hq : q ∈ T := by rw [← h5]; simp
        have hr : r ∈ T := by rw [← h5]; simp
        rw [hTe] at hp hq hr
        simp only [mem_insert, mem_singleton] at hp hq hr
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
          rcases hr with rfl | rfl | rfl <;> first
          | exact absurd rfl h1
          | exact absurd rfl h2
          | exact absurd rfl h3'
          | exact Or.inl ⟨rfl, rfl, rfl⟩
          | exact Or.inr ⟨rfl, rfl, rfl⟩
          | exact absurd h4 n1
          | exact absurd h4.symm n1
          | exact absurd h4 n2
          | exact absurd h4.symm n2
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨hyx, hxz.symm, hyz, e1⟩, hTe.symm⟩
        · refine ⟨⟨hxz.symm, hyx, hyz.symm, e1.symm⟩, ?_⟩
          rw [hTe]; ext w; simp only [mem_insert, mem_singleton]; tauto
    rw [this, card_pair]
    intro h
    exact hyz (Prod.mk.inj (Prod.mk.inj h).2).1
  · rintro ⟨p, q, r⟩ h
    simp only [corners, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨card_eq_three.mpr ⟨p, q, r, h1.symm, h2.symm, h3, rfl⟩, fun hm => ?_⟩
    exact hm q (by simp) p (by simp) r (by simp) h1 h2.symm h3 (by rw [hsymm]; exact h4)

lemma mixed_formula (k : ℕ) (hV : Fintype.card V = 2 * k + 1) (hL : Fintype.card L = k) :
    ∑ v, ∑ l, deg c v l ^ 2 + 2 * #((powersetCard 3 (univ : Finset V)).filter fun T => Mixed c T) =
      2 * (2 * k + 1).choose 3 + (2 * k + 1) * (2 * k) := by
  have h1 := card_filter_add_card_filter_not (s := powersetCard 3 (univ : Finset V)) (Mixed c)
  rw [card_powersetCard, card_univ, hV] at h1
  have h2 := corners_card c
  have h3 : ∑ v : V, ∑ l, deg c v l = (2 * k + 1) * (2 * k) := by
    simp only [deg_sum, hV, sum_const, card_univ, smul_eq_mul, Nat.add_sub_cancel]
  rw [h3, corners_two c hsymm hno] at h2
  linarith
end count

/-- The language of two members of the example: member 2k is the center, the others sit on a
circle; the pairs on the circle are sorted by their sum modulo 2k. -/
def zig (k i j : ℕ) : ℕ :=
  if i = 2 * k then (if j < k then j else j - k)
  else if j = 2 * k then (if i < k then i else i - k)
  else if i + j < 2 * k then (i + j) / 2 else (i + j - 2 * k) / 2

lemma zig_lt (k i j : ℕ) (hi : i < 2 * k + 1) (hj : j < 2 * k + 1) (hij : i ≠ j) :
    zig k i j < k := by
  unfold zig; split_ifs <;> omega

lemma zig_symm (k i j : ℕ) (hi : i < 2 * k + 1) (hj : j < 2 * k + 1) : zig k i j = zig k j i := by
  unfold zig; split_ifs <;> omega

lemma zig_tri (k x y z : ℕ) (hk : 2 ≤ k) (hx : x < 2 * k + 1) (hy : y < 2 * k + 1)
    (hz : z < 2 * k + 1) (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z)
    (e1 : zig k x y = zig k y z) (e2 : zig k y z = zig k x z) : False := by
  unfold zig at e1 e2; split_ifs at e1 e2 <;> omega

lemma zig_two (k v a b d : ℕ) (hv : v < 2 * k + 1) (ha : a < 2 * k + 1) (hb : b < 2 * k + 1)
    (hd : d < 2 * k + 1) (h1 : a ≠ v) (h2 : b ≠ v) (h3 : d ≠ v) (h4 : a ≠ b) (h5 : a ≠ d)
    (h6 : b ≠ d) (e1 : zig k v a = zig k v b) (e2 : zig k v b = zig k v d) : False := by
  unfold zig at e1 e2; split_ifs at e1 e2 <;> omega

/-- For k = 1 the condition of the problem cannot hold. -/
theorem tst2013_p1_one (c : Fin (2 * 1 + 1) → Fin (2 * 1 + 1) → Fin 1) :
    ¬ ∀ x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = c y z ∧ c y z = c x z) := fun h =>
  h 0 1 2 (by decide) (by decide) (by decide) ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- USA TST 2013 Problem 1. There are 2k + 1 members and k languages, and c x y is the language of
the pair x, y (so c x y = c y x; the value c x x has no meaning and is never used). No three
members use only one language among them. A is the number of three-member subsets whose three pairs
use different languages. For k ≥ 2 the maximum of A is C(2k+1, 3) - k(2k+1). For k = 1 no such
choice of languages exists, see `tst2013_p1_one`. (The subtraction is not cut off: see
`tst2013_p1_value`.) -/
theorem tst2013_p1 (k : ℕ) (hk : 2 ≤ k) :
    IsGreatest {A : ℕ | ∃ c : Fin (2 * k + 1) → Fin (2 * k + 1) → Fin k,
      (∀ x y, c x y = c y x) ∧
      (∀ x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = c y z ∧ c y z = c x z)) ∧
      A = {T : Finset (Fin (2 * k + 1)) | #T = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
        x ≠ y → y ≠ z → x ≠ z → c x y ≠ c y z}.ncard}
      ((2 * k + 1).choose 3 - k * (2 * k + 1)) := by
  have hset : ∀ c : Fin (2 * k + 1) → Fin (2 * k + 1) → Fin k,
      {T : Finset (Fin (2 * k + 1)) | #T = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
        x ≠ y → y ≠ z → x ≠ z → c x y ≠ c y z}.ncard =
      #((powersetCard 3 (univ : Finset (Fin (2 * k + 1)))).filter fun T => Mixed c T) := by
    intro c
    rw [← Set.ncard_coe_finset]
    congr 1
    ext T
    simp only [Set.mem_ofPred_eq, coe_filter, mem_powersetCard, subset_univ, true_and]
    rfl
  constructor
  · let c : Fin (2 * k + 1) → Fin (2 * k + 1) → Fin k := fun x y =>
      if h : x = y then ⟨0, by omega⟩ else
        ⟨zig k x y, zig_lt k x y x.2 y.2 fun e => h (Fin.ext e)⟩
    have cv : ∀ x y, x ≠ y → (c x y : ℕ) = zig k x y := fun x y h => by
      simp only [c, h, dite_false]
    have hsymm : ∀ x y, c x y = c y x := by
      intro x y
      by_cases h : x = y
      · rw [h]
      · apply Fin.ext
        rw [cv x y h, cv y x (Ne.symm h), zig_symm k x y x.2 y.2]
    have hno : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = c y z ∧ c y z = c x z) := by
      rintro x y z h1 h2 h3 ⟨e1, e2⟩
      have e1 := congrArg Fin.val e1
      have e2 := congrArg Fin.val e2
      rw [cv _ _ h1, cv _ _ h2] at e1
      rw [cv _ _ h2, cv _ _ h3] at e2
      exact zig_tri k x y z hk x.2 y.2 z.2 (fun e => h1 (Fin.ext e)) (fun e => h2 (Fin.ext e))
        (fun e => h3 (Fin.ext e)) e1 e2
    have hle : ∀ v l, deg c v l ≤ 2 := by
      intro v l
      by_contra h
      obtain ⟨a, b, d, ha, hb, hd, h1, h2, h3⟩ := two_lt_card_iff.mp (not_le.mp h)
      simp only [mem_filter, mem_univ, true_and] at ha hb hd
      have e1 := congrArg Fin.val (ha.2.trans hb.2.symm)
      have e2 := congrArg Fin.val (hb.2.trans hd.2.symm)
      rw [cv _ _ ha.1.symm, cv _ _ hb.1.symm] at e1
      rw [cv _ _ hb.1.symm, cv _ _ hd.1.symm] at e2
      exact zig_two k v a b d v.2 a.2 b.2 d.2 (fun e => ha.1 (Fin.ext e))
        (fun e => hb.1 (Fin.ext e)) (fun e => hd.1 (Fin.ext e)) (fun e => h1 (Fin.ext e))
        (fun e => h2 (Fin.ext e)) (fun e => h3 (Fin.ext e)) e1 e2
    have heq : ∀ v l, deg c v l = 2 := by
      intro v
      have hs := deg_sum c v
      rw [Fintype.card_fin, Nat.add_sub_cancel] at hs
      have : ∑ l, deg c v l = ∑ _l : Fin k, 2 := by
        rw [hs]; simp [mul_comm]
      have := (sum_eq_sum_iff_of_le fun l _ => hle v l).mp this
      exact fun l => this l (mem_univ l)
    refine ⟨c, hsymm, hno, ?_⟩
    rw [hset]
    have h := mixed_formula c hsymm hno k (Fintype.card_fin _) (Fintype.card_fin _)
    simp only [heq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    have e : (2 * k + 1) * (k * 2 ^ 2) = 4 * (k * (2 * k + 1)) := by ring
    have e' : (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) := by ring
    omega
  · rintro A ⟨c, hsymm, hno, rfl⟩
    rw [hset]
    have h := mixed_formula c hsymm hno k (Fintype.card_fin _) (Fintype.card_fin _)
    have hge : (2 * k + 1) * (4 * k) ≤ ∑ v, ∑ l, deg c v l ^ 2 := by
      have : ∀ v ∈ (univ : Finset (Fin (2 * k + 1))), 4 * k ≤ ∑ l, deg c v l ^ 2 := by
        intro v _
        have hs := deg_sum c v
        rw [Fintype.card_fin, Nat.add_sub_cancel] at hs
        have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k))) (f := deg c v)
        rw [hs, card_univ, Fintype.card_fin] at hcs
        have : k * (4 * k) ≤ k * ∑ l, deg c v l ^ 2 := by
          calc k * (4 * k) = (2 * k) ^ 2 := by ring
            _ ≤ _ := hcs
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have := card_nsmul_le_sum _ _ _ this
      simpa using this
    have e : (2 * k + 1) * (4 * k) = 4 * (k * (2 * k + 1)) := by ring
    have e' : (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) := by ring
    omega

/-- The value of the maximum: 3A = 2k(k-2)(2k+1), here with k = j + 2. -/
theorem tst2013_p1_value (j : ℕ) :
    (2 * (j + 2) + 1).choose 3 = (j + 2) * (2 * (j + 2) + 1) +
      2 * (j + 2) * j * (2 * (j + 2) + 1) / 3 := by
  have h : (2 * (j + 2) + 1).choose 3 * 6 = (2 * j + 5) * (2 * j + 4) * (2 * j + 3) := by
    have := Nat.descFactorial_eq_factorial_mul_choose (2 * (j + 2) + 1) 3
    simp only [Nat.descFactorial, Nat.factorial] at this
    have e1 : 2 * (j + 2) + 1 - 0 = 2 * j + 5 := by omega
    have e2 : 2 * (j + 2) + 1 - 1 = 2 * j + 4 := by omega
    have e3 : 2 * (j + 2) + 1 - 2 = 2 * j + 3 := by omega
    rw [e1, e2, e3] at this
    linarith
  have h2 : 3 * ((2 * (j + 2) + 1).choose 3) =
      3 * ((j + 2) * (2 * (j + 2) + 1)) + 2 * (j + 2) * j * (2 * (j + 2) + 1) := by
    have : 2 * (3 * ((2 * (j + 2) + 1).choose 3)) =
      2 * (3 * ((j + 2) * (2 * (j + 2) + 1)) + 2 * (j + 2) * j * (2 * (j + 2) + 1)) := by
      calc _ = (2 * (j + 2) + 1).choose 3 * 6 := by ring
        _ = _ := by rw [h]; ring
    omega
  omega

#print axioms tst2013_p1
