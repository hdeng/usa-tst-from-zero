import Mathlib

open Finset

/-- Two points of ℤ × ℤ at distance 1. Used for lattice points, and for cells sharing a side. -/
def Near (p q : ℤ × ℤ) : Prop :=
  (p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1)) ∨ (p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1))

/-- The wall (unit edge, a pair of lattice points) between two neighboring cells. The cell (x, y) is
the unit square with corners (x, y), (x+1, y), (x+1, y+1), (x, y+1). -/
def wall (c d : ℤ × ℤ) : Sym2 (ℤ × ℤ) :=
  s((max c.1 d.1, max c.2 d.2), (min c.1 d.1 + 1, min c.2 d.2 + 1))

/-- Lattice points A_0, …, A_k, neighbors at distance 1, pairwise distinct except possibly
A_0 = A_k. -/
def IsRoute (A : ℕ → ℤ × ℤ) (k : ℕ) : Prop :=
  (∀ i < k, Near (A i) (A (i + 1))) ∧ ∀ i j, i < j → j ≤ k → A i = A j → i = 0 ∧ j = k

/-- The walls A_0A_1, …, A_(k-1)A_k. -/
def walls (A : ℕ → ℤ × ℤ) (k : ℕ) : Finset (Sym2 (ℤ × ℤ)) :=
  (range k).image fun i => s(A i, A (i + 1))

/-- A levee: a connected path or loop that does not meet itself. -/
def IsLevee (W : Finset (Sym2 (ℤ × ℤ))) : Prop := ∃ A k, IsRoute A k ∧ W = walls A k

/-- A closed loop. (k ≥ 3 excludes one wall walked forth and back.) -/
def IsLoop (W : Finset (Sym2 (ℤ × ℤ))) : Prop :=
  ∃ A k, 3 ≤ k ∧ IsRoute A k ∧ A 0 = A k ∧ W = walls A k

/-- Water can pass from cell c to cell d. -/
def Open (W : Finset (Sym2 (ℤ × ℤ))) (c d : ℤ × ℤ) : Prop := Near c d ∧ wall c d ∉ W

/-- A cell is inside when only finitely many cells can be reached from it without crossing a wall. -/
def Inside (W : Finset (Sym2 (ℤ × ℤ))) (c : ℤ × ℤ) : Prop :=
  {d | Relation.ReflTransGen (Open W) c d}.Finite

/-- The flooded cells after n turns of Poseidon, when E i is the levee after turn i of Hephaestus. -/
def flood (F : Set (ℤ × ℤ)) (E : ℕ → Finset (Sym2 (ℤ × ℤ))) : ℕ → Set (ℤ × ℤ)
  | 0 => F
  | n + 1 => flood F E n ∪ {d | ∃ c ∈ flood F E n, Open (E (n + 1)) c d}

/-- Hephaestus can win against the initial cells F: he builds levees E 1 ⊂ E 2 ⊂ … ⊂ E N, at least one
new wall each turn, total length at most α n after turn n, and E N is a closed loop with all flooded
cells (after the N - 1 turns of Poseidon so far) in its interior. -/
def CanWin (α : ℝ) (F : Set (ℤ × ℤ)) : Prop :=
  ∃ N > 0, ∃ E : ℕ → Finset (Sym2 (ℤ × ℤ)), E 0 = ∅ ∧
    (∀ n < N, E n ⊂ E (n + 1) ∧ IsLevee (E (n + 1)) ∧ (#(E (n + 1)) : ℝ) ≤ α * ((n + 1 : ℕ) : ℝ)) ∧
    IsLoop (E N) ∧ ∀ c ∈ flood F E (N - 1), Inside (E N) c

lemma Near.symm {p q : ℤ × ℤ} (h : Near p q) : Near q p := by unfold Near at *; omega

lemma Near.ne {p q : ℤ × ℤ} (h : Near p q) : p ≠ q := by
  rintro rfl; unfold Near at h; omega

lemma wall_comm (c d : ℤ × ℤ) : wall c d = wall d c := by
  unfold wall; rw [max_comm c.1, max_comm c.2, min_comm c.1, min_comm c.2]

lemma Open.symm {W} {c d : ℤ × ℤ} (h : Open W c d) : Open W d c := ⟨h.1.symm, by rw [wall_comm]; exact h.2⟩

/-- The two cells at the wall PQ. -/
def cell1 (P Q : ℤ × ℤ) : ℤ × ℤ := (min P.1 Q.1, min P.2 Q.2)
def cell2 (P Q : ℤ × ℤ) : ℤ × ℤ :=
  if P.2 = Q.2 then (min P.1 Q.1, P.2 - 1) else (P.1 - 1, min P.2 Q.2)

lemma cells_near {P Q : ℤ × ℤ} (h : Near P Q) : Near (cell1 P Q) (cell2 P Q) := by
  obtain ⟨a, b⟩ := P
  obtain ⟨c, d⟩ := Q
  unfold Near at h
  unfold cell1 cell2 Near
  simp only at h ⊢
  split_ifs with h1 <;> simp only [and_true, true_and] <;> omega

lemma cells_wall {P Q : ℤ × ℤ} (h : Near P Q) : wall (cell1 P Q) (cell2 P Q) = s(P, Q) := by
  obtain ⟨a, b⟩ := P
  obtain ⟨c, d⟩ := Q
  unfold Near at h
  unfold wall cell1 cell2
  simp only at h ⊢
  split_ifs with h1 <;> simp only [Sym2.eq_iff, Prod.mk.injEq] <;> omega

lemma wall_inj {a b c d : ℤ × ℤ} (h : Near a b) (h' : Near c d) (e : wall a b = wall c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  unfold Near at h h'
  unfold wall at e
  simp only [Sym2.eq_iff, Prod.mk.injEq] at h h' e ⊢
  omega

/-! ### A loop and a finite region: parity at the lattice points -/

/-- The wall PQ is on the border of S. -/
def Bd (S : Set (ℤ × ℤ)) (P Q : ℤ × ℤ) : Prop := ¬ (cell1 P Q ∈ S ↔ cell2 P Q ∈ S)

lemma Bd.symm {S} {P Q : ℤ × ℤ} (hn : Near P Q) (h : Bd S P Q) : Bd S Q P := by
  have h1 : cell1 Q P = cell1 P Q := by unfold cell1; rw [min_comm, min_comm Q.2]
  have h2 : cell2 Q P = cell2 P Q := by
    unfold Near at hn
    unfold cell2
    split_ifs with a b b
    · rw [min_comm, a]
    · exact absurd a.symm b
    · exact absurd b.symm a
    · rw [min_comm]; congr 1; omega
  unfold Bd at *
  rwa [h1, h2]

lemma parity (S : Set (ℤ × ℤ)) {P Q : ℤ × ℤ} (hn : Near P Q) (h : Bd S P Q) :
    ∃ Q', Near P Q' ∧ Q' ≠ Q ∧ Bd S P Q' := by
  obtain ⟨x, y⟩ := P
  obtain ⟨p, q⟩ := Q
  have e1 : ∀ z : ℤ, min z (z + 1) = z := fun z => by omega
  have e2 : ∀ z : ℤ, min z (z - 1) = z - 1 := fun z => by omega
  have r : Bd S (x, y) (x + 1, y) ↔ ¬ ((x, y) ∈ S ↔ (x, y - 1) ∈ S) := by
    simp only [Bd, cell1, cell2, ite_true, e1, min_self]
  have l : Bd S (x, y) (x - 1, y) ↔ ¬ ((x - 1, y) ∈ S ↔ (x - 1, y - 1) ∈ S) := by
    simp only [Bd, cell1, cell2, ite_true, e2, min_self]
  have u : Bd S (x, y) (x, y + 1) ↔ ¬ ((x, y) ∈ S ↔ (x - 1, y) ∈ S) := by
    simp only [Bd, cell1, cell2, e1, min_self]
    rw [ite_eq_right (by omega)]
  have d : Bd S (x, y) (x, y - 1) ↔ ¬ ((x, y - 1) ∈ S ↔ (x - 1, y - 1) ∈ S) := by
    simp only [Bd, cell1, cell2, e2, min_self]
    rw [ite_eq_right (by omega)]
  have nr : Near (x, y) (x + 1, y) := Or.inr ⟨rfl, Or.inl rfl⟩
  have nl : Near (x, y) (x - 1, y) := Or.inr ⟨rfl, Or.inr (sub_add_cancel x 1).symm⟩
  have nu : Near (x, y) (x, y + 1) := Or.inl ⟨rfl, Or.inl rfl⟩
  have nd : Near (x, y) (x, y - 1) := Or.inl ⟨rfl, Or.inr (sub_add_cancel y 1).symm⟩
  by_contra hno
  push Not at hno
  have key : ∀ Q', Near (x, y) Q' → Q' ≠ (p, q) → ¬ Bd S (x, y) Q' := hno
  have hc : (p, q) = (x + 1, y) ∨ (p, q) = (x - 1, y) ∨ (p, q) = (x, y + 1) ∨ (p, q) = (x, y - 1) := by
    unfold Near at hn; simp only [Prod.mk.injEq] at hn ⊢; omega
  have ne1 : ((x + 1, y) : ℤ × ℤ) ≠ (x - 1, y) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have ne2 : ((x + 1, y) : ℤ × ℤ) ≠ (x, y + 1) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have ne3 : ((x + 1, y) : ℤ × ℤ) ≠ (x, y - 1) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have ne4 : ((x - 1, y) : ℤ × ℤ) ≠ (x, y + 1) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have ne5 : ((x - 1, y) : ℤ × ℤ) ≠ (x, y - 1) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have ne6 : ((x, y + 1) : ℤ × ℤ) ≠ (x, y - 1) := by simp only [ne_eq, Prod.mk.injEq]; omega
  rcases hc with hc | hc | hc | hc <;> rw [hc] at key h
  · have k1 := key _ nl ne1.symm; have k2 := key _ nu ne2.symm; have k3 := key _ nd ne3.symm
    rw [r] at h; rw [l, not_not] at k1; rw [u, not_not] at k2; rw [d, not_not] at k3
    exact h (k2.trans (k1.trans k3.symm))
  · have k1 := key _ nr ne1; have k2 := key _ nu ne4.symm; have k3 := key _ nd ne5.symm
    rw [l] at h; rw [r, not_not] at k1; rw [u, not_not] at k2; rw [d, not_not] at k3
    exact h (k2.symm.trans (k1.trans k3))
  · have k1 := key _ nr ne2; have k2 := key _ nl ne4; have k3 := key _ nd ne6.symm
    rw [u] at h; rw [r, not_not] at k1; rw [l, not_not] at k2; rw [d, not_not] at k3
    exact h (k1.trans (k3.trans k2.symm))
  · have k1 := key _ nr ne3; have k2 := key _ nl ne5; have k3 := key _ nu ne6
    rw [d] at h; rw [r, not_not] at k1; rw [l, not_not] at k2; rw [u, not_not] at k3
    exact h (k1.symm.trans (k3.trans k2))

/-- From a cell of a finite set one leaves the set in every direction. -/
lemma leaves (S : Set (ℤ × ℤ)) (hS : S.Finite) (c u : ℤ × ℤ) (hu : u ≠ 0) (hc : c ∈ S) :
    ∃ t : ℕ, (∀ r ≤ t, c + (r : ℤ) • u ∈ S) ∧ c + ((t + 1 : ℕ) : ℤ) • u ∉ S := by
  classical
  have hex : ∃ t : ℕ, c + (t : ℤ) • u ∉ S := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective fun t : ℕ => c + (t : ℤ) • u := by
      intro a b h
      have h1 : (a : ℤ) • u = (b : ℤ) • u := add_left_cancel h
      have h2 : ((a : ℤ) - b) • u = 0 := by rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.mp h2 with h3 | h3
      · omega
      · exact absurd h3 hu
    exact Set.infinite_of_injective_forall_mem hinj hno hS
  have h1 := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := by
    intro h; rw [h] at h1; exact h1 (by simpa using hc)
  refine ⟨Nat.find hex - 1, fun r hr => ?_, ?_⟩
  · by_contra h
    have := Nat.find_min' hex h
    omega
  · rwa [Nat.sub_add_cancel (by omega)]

/-- If a finite nonempty set of cells can only be left through walls of a loop, then every wall of the
loop has one side in the set and the other side not in the set. -/
lemma full {W : Finset (Sym2 (ℤ × ℤ))} (hW : IsLoop W) (S : Set (ℤ × ℤ)) (hS : S.Finite)
    (hne : S.Nonempty) (hcl : ∀ c ∈ S, ∀ d, Open W c d → d ∈ S) :
    ∀ c d, Near c d → wall c d ∈ W → (c ∈ S ↔ d ∉ S) := by
  obtain ⟨A, K, hK, ⟨hA1, hA2⟩, hA0, rfl⟩ := hW
  let B : ℕ → ℤ × ℤ := fun i => A (i % K)
  have hB1 : ∀ i, B (i + 1) = A (i % K + 1) := by
    intro i
    have h := Nat.mod_lt i (by omega : 0 < K)
    simp only [B]
    by_cases h1 : i % K + 1 < K
    · rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h1]
    · have h2 : i % K + 1 = K := by omega
      rw [← Nat.mod_add_mod, h2, Nat.mod_self, hA0]
  have hBn : ∀ i, Near (B i) (B (i + 1)) := fun i => by
    rw [hB1]; exact hA1 _ (Nat.mod_lt i (by omega))
  have hBi : ∀ i j, B i = B j → i % K = j % K := by
    intro i j h
    have h1 := Nat.mod_lt i (by omega : 0 < K)
    have h2 := Nat.mod_lt j (by omega : 0 < K)
    by_contra hne
    rcases lt_or_gt_of_ne hne with h3 | h3
    · have := hA2 _ _ h3 (by omega) h; omega
    · have := hA2 _ _ h3 (by omega) h.symm; omega
  have hBm : ∀ i, s(B i, B (i + 1)) ∈ walls A K := fun i => by
    rw [hB1]; exact mem_image.mpr ⟨i % K, mem_range.mpr (Nat.mod_lt i (by omega)), rfl⟩
  have hBm' : ∀ e ∈ walls A K, ∃ i, e = s(B i, B (i + 1)) := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    have hi := mem_range.mp hi
    exact ⟨i, by rw [hB1]; simp only [B]; rw [Nat.mod_eq_of_lt hi]⟩
  have hbw : ∀ P Q, Near P Q → Bd S P Q → s(P, Q) ∈ walls A K := by
    intro P Q hn hb
    by_contra hno
    rw [← cells_wall hn] at hno
    have ho : Open (walls A K) (cell1 P Q) (cell2 P Q) := ⟨cells_near hn, hno⟩
    exact hb ⟨fun h => hcl _ h _ ho, fun h => hcl _ h _ ho.symm⟩
  have hnext : ∀ i, Bd S (B i) (B (i + 1)) → Bd S (B (i + 1)) (B (i + 1 + 1)) := by
    intro i hi
    obtain ⟨Q, hQ1, hQ2, hQ3⟩ := parity S (hBn i).symm (hi.symm (hBn i))
    obtain ⟨j, hj⟩ := hBm' _ (hbw _ _ hQ1 hQ3)
    have hcong : ∀ a b, a % K = b % K → B a = B b := fun a b h => by simp only [B]; rw [h]
    rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 := hBi _ _ h1
      have : B (j + 1) = B (i + 1 + 1) := hcong _ _ (by rw [← Nat.mod_add_mod, ← h3, Nat.mod_add_mod])
      rw [← this, ← h2]; exact hQ3
    · exfalso
      have h3 := hBi _ _ h1
      have h4 : i % K = j % K := Nat.ModEq.add_right_cancel' 1 h3
      exact hQ2 (h2.trans (hcong _ _ h4.symm))
  have hside : ∀ i c d, Near c d → wall c d = s(B i, B (i + 1)) →
      (Bd S (B i) (B (i + 1)) ↔ (c ∈ S ↔ d ∉ S)) := by
    intro i c d hn hw
    rw [← cells_wall (hBn i)] at hw
    unfold Bd
    rcases wall_inj hn (cells_near (hBn i)) hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  obtain ⟨c, hc⟩ := hne
  obtain ⟨t, ht1, ht2⟩ := leaves S hS c (1, 0) (by simp) hc
  have hn : Near (c + (t : ℤ) • ((1, 0) : ℤ × ℤ)) (c + ((t + 1 : ℕ) : ℤ) • ((1, 0) : ℤ × ℤ)) := by
    unfold Near
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    omega
  have hw : wall (c + (t : ℤ) • ((1, 0) : ℤ × ℤ)) (c + ((t + 1 : ℕ) : ℤ) • ((1, 0) : ℤ × ℤ)) ∈ walls A K := by
    by_contra h
    exact ht2 (hcl _ (ht1 t le_rfl) _ ⟨hn, h⟩)
  obtain ⟨i0, hi0⟩ := hBm' _ hw
  have h0 : Bd S (B i0) (B (i0 + 1)) :=
    (hside i0 _ _ hn hi0).mpr ⟨fun _ => ht2, fun _ => ht1 t le_rfl⟩
  have hall : ∀ m, Bd S (B (i0 + m)) (B (i0 + m + 1)) := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih => exact hnext _ ih
  intro c d hn hw
  obtain ⟨i, hi⟩ := hBm' _ hw
  refine (hside i c d hn hi).mp ?_
  have h1 := hall (i + K * i0 - i0)
  have h2 : i0 ≤ K * i0 := Nat.le_mul_of_pos_left i0 (by omega)
  have h3 : i0 + (i + K * i0 - i0) = i + K * i0 := by omega
  rw [h3] at h1
  have e1 : B (i + K * i0) = B i := by simp only [B]; rw [Nat.add_mul_mod_self_left]
  have e2 : B (i + K * i0 + 1) = B (i + 1) := by
    rw [show i + K * i0 + 1 = i + 1 + K * i0 by ring]; simp only [B]; rw [Nat.add_mul_mod_self_left]
  rwa [e1, e2] at h1

/-- The interior of the loop is one finite region. -/
lemma region {W : Finset (Sym2 (ℤ × ℤ))} (hW : IsLoop W) (c0 : ℤ × ℤ) (h0 : Inside W c0) :
    ∃ C : Set (ℤ × ℤ), C.Finite ∧ c0 ∈ C ∧ (∀ c, Inside W c → c ∈ C) ∧
      ∀ c d, Near c d → (wall c d ∈ W ↔ ¬ (c ∈ C ↔ d ∈ C)) := by
  have hcl : ∀ x c, Relation.ReflTransGen (Open W) x c → ∀ d, Open W c d →
      Relation.ReflTransGen (Open W) x d := fun x c h d hd => h.tail hd
  have hsymm : ∀ x y, Relation.ReflTransGen (Open W) x y → Relation.ReflTransGen (Open W) y x :=
    fun x y h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h ih => exact Relation.ReflTransGen.head h.symm ih
  have hf := fun x (hx : Inside W x) => full hW {d | Relation.ReflTransGen (Open W) x d} hx
    ⟨x, Relation.ReflTransGen.refl⟩ (hcl x)
  refine ⟨{d | Relation.ReflTransGen (Open W) c0 d}, h0, Relation.ReflTransGen.refl, ?_, ?_⟩
  · intro x hx
    by_contra hno
    have hno : ¬ Relation.ReflTransGen (Open W) c0 x := hno
    let U : Set (ℤ × ℤ) := {d | Relation.ReflTransGen (Open W) c0 d} ∪ {d | Relation.ReflTransGen (Open W) x d}
    have hU : U.Finite := h0.union hx
    have hdis : ∀ d, Relation.ReflTransGen (Open W) c0 d → ¬ Relation.ReflTransGen (Open W) x d :=
      fun d h1 h2 => hno (h1.trans (hsymm _ _ h2))
    have hstep : ∀ c ∈ U, ∀ d, Near c d → d ∈ U := by
      intro c hc d hn
      by_cases hw : wall c d ∈ W
      · have f1 := hf c0 h0 c d hn hw
        have f2 := hf x hx c d hn hw
        rcases hc with hc | hc
        · right
          by_contra h
          exact hdis c hc (f2.mpr h)
        · left
          by_contra h
          exact hdis c (f1.mpr h) hc
      · rcases hc with hc | hc
        · exact Or.inl (hcl _ _ hc _ ⟨hn, hw⟩)
        · exact Or.inr (hcl _ _ hc _ ⟨hn, hw⟩)
    obtain ⟨t, h1, h2⟩ := leaves U hU c0 (1, 0) (by simp) (Or.inl Relation.ReflTransGen.refl)
    refine h2 (hstep _ (h1 t le_rfl) _ ?_)
    unfold Near
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    omega
  · intro c d hn
    constructor
    · intro hw
      have := hf c0 h0 c d hn hw
      tauto
    · intro h
      by_contra hw
      exact h ⟨fun h => hcl _ _ h _ ⟨hn, hw⟩, fun h => hcl _ _ h _ (Open.symm ⟨hn, hw⟩)⟩

/-! ### α ≤ 2 is not enough -/

def dirs : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

lemma dirs_iff (u : ℤ × ℤ) : u ∈ dirs ↔ u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) := by
  simp only [dirs, mem_insert, mem_singleton]

/-- Coordinate along the direction u. -/
def dot (u p : ℤ × ℤ) : ℤ := u.1 * p.1 + u.2 * p.2

lemma near_dir {p u : ℤ × ℤ} (hu : u ∈ dirs) : Near p (p + u) := by
  obtain ⟨a, b⟩ := p
  rcases (dirs_iff u).mp hu with rfl | rfl | rfl | rfl <;> simp [Near]

lemma dot_near {p q u : ℤ × ℤ} (hu : u ∈ dirs) (h : Near p q) :
    |dot u q - dot u p| ≤ 1 ∧ (dot u q = dot u p + 1 → q = p + u) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  unfold Near at h
  unfold dot
  rw [abs_le]
  rcases (dirs_iff u).mp hu with rfl | rfl | rfl | rfl <;>
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at h ⊢ <;> omega

lemma dot_move {p u : ℤ × ℤ} (hu : u ∈ dirs) (r : ℤ) : dot u (p + r • u) = dot u p + r := by
  obtain ⟨a, b⟩ := p
  unfold dot
  rcases (dirs_iff u).mp hu with rfl | rfl | rfl | rfl <;> simp <;> ring

lemma flood_mono (F : Set (ℤ × ℤ)) (E : ℕ → Finset (Sym2 (ℤ × ℤ))) {m n : ℕ} (h : m ≤ n) :
    flood F E m ⊆ flood F E n := by
  induction n, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact ih.trans Set.subset_union_left

/-- A route of the water: cell c i is flooded exactly on turn i. -/
lemma water_route (F : Set (ℤ × ℤ)) (E : ℕ → Finset (Sym2 (ℤ × ℤ))) (N : ℕ)
    (hE : ∀ i j, i ≤ j → j ≤ N → E i ⊆ E j) : ∀ m ≤ N, ∀ x ∈ flood F E m,
    (∀ i < m, x ∉ flood F E i) → ∃ c : ℕ → ℤ × ℤ, c m = x ∧ (∀ i ≤ m, c i ∈ flood F E i) ∧
      (∀ i ≤ m, ∀ j < i, c i ∉ flood F E j) ∧ ∀ i < m, Near (c i) (c (i + 1)) := by
  intro m
  induction m with
  | zero =>
    intro _ x hx _
    refine ⟨fun _ => x, rfl, fun i hi => ?_, fun i hi j hj => by omega, fun i hi => by omega⟩
    rw [Nat.le_zero.mp hi]; exact hx
  | succ m ih =>
    intro hm x hx hnew
    rcases hx with hx | ⟨y, hy, hn, hw⟩
    · exact absurd hx (hnew m (by omega))
    · obtain ⟨c, c1, c2, c3, c4⟩ := ih (by omega) y hy (by
        intro i hi hyi
        refine hnew (i + 1) (by omega) (Or.inr ⟨y, hyi, hn, fun h => hw (hE _ _ (by omega) hm h)⟩))
      refine ⟨fun i => if i ≤ m then c i else x, ite_eq_right (by omega), fun i hi => ?_,
        fun i hi j hj => ?_, fun i hi => ?_⟩
      · by_cases h : i ≤ m
        · simp only [ite_eq_left h]; exact c2 i h
        · simp only [ite_eq_right h]
          rw [show i = m + 1 by omega]; exact Or.inr ⟨y, hy, hn, hw⟩
      · by_cases h : i ≤ m
        · simp only [ite_eq_left h]; exact c3 i h j hj
        · simp only [ite_eq_right h]; exact hnew j (by omega)
      · beta_reduce
        rw [ite_eq_left (by omega : i ≤ m)]
        by_cases h : i + 1 ≤ m
        · rw [ite_eq_left h]; exact c4 i (by omega)
        · rw [ite_eq_right h, show i = m by omega, c1]; exact hn

lemma lower (α : ℝ) (hα : α ≤ 2) : ¬ CanWin α {((0, 0) : ℤ × ℤ)} := by
  classical
  rintro ⟨N, hN, E, -, hstep, hloop, hin⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hin
  have hE : ∀ i j, i ≤ j → j ≤ n + 1 → E i ⊆ E j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => subset_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (hstep j (by omega)).1.subset
  have h00 : ∀ m, ((0, 0) : ℤ × ℤ) ∈ flood {((0, 0) : ℤ × ℤ)} E m := fun m =>
    flood_mono _ E (Nat.zero_le m) (Set.mem_singleton _)
  obtain ⟨C, hC, -, hCin, hCw⟩ := region hloop _ (hin _ (h00 n))
  generalize ({((0, 0) : ℤ × ℤ)} : Set (ℤ × ℤ)) = F at *
  have hFC : ∀ m ≤ n, flood F E m ⊆ C := fun m hm x hx => hCin x (hin x (flood_mono F E hm hx))
  -- inside the loop the water is never stopped
  have hflow : ∀ m ≤ n, ∀ x ∈ flood F E m, ∀ y ∈ C, Near x y → y ∈ flood F E (m + 1) := by
    intro m hm x hx y hy hn
    refine Or.inr ⟨x, hx, hn, fun hw => ?_⟩
    exact (hCw x y hn).mp (hE _ _ (by omega) le_rfl hw) ⟨fun _ => hy, fun _ => hFC m hm hx⟩
  -- something new is flooded on each turn
  have hnew : ∀ m < n, ∃ x ∈ flood F E (m + 1), x ∉ flood F E m := by
    intro m hm
    by_contra hno
    push Not at hno
    have hcl : ∀ c ∈ flood F E m, ∀ d, Open (E (m + 1)) c d → d ∈ flood F E m :=
      fun c hc d hd => hno d (Or.inr ⟨c, hc, hd⟩)
    have hsub := hE (m + 1) (n + 1) (by omega) le_rfl
    have hb := full hloop (flood F E m) (hC.subset (hFC m (by omega))) ⟨_, h00 m⟩
      fun c hc d hd => hcl c hc d ⟨hd.1, fun h => hd.2 (hsub h)⟩
    obtain ⟨w, hw, hw'⟩ := exists_of_ssubset
      ((hstep (m + 1) (by omega)).1.trans_subset (hE (m + 1 + 1) (n + 1) (by omega) le_rfl))
    obtain ⟨A, k, -, ⟨hA, -⟩, -, hAw⟩ := hloop
    have hw2 := hw
    rw [hAw] at hw2
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw2
    have hn := hA i (mem_range.mp hi)
    rw [← cells_wall hn] at hw hw'
    have hn' := cells_near hn
    have h1 := hb _ _ hn' hw
    have ho : Open (E (m + 1)) _ _ := ⟨hn', hw'⟩
    by_cases h2 : cell1 (A i) (A (i + 1)) ∈ flood F E m
    · exact h1.mp h2 (hcl _ h2 _ ho)
    · have h3 : cell2 (A i) (A (i + 1)) ∈ flood F E m := by by_contra h3; exact h2 (h1.mpr h3)
      exact h2 (hcl _ h3 _ ho.symm)
  obtain ⟨c, c2, c3, c4⟩ : ∃ c : ℕ → ℤ × ℤ, (∀ i ≤ n, c i ∈ flood F E i) ∧
      (∀ i ≤ n, ∀ j < i, c i ∉ flood F E j) ∧ ∀ i < n, Near (c i) (c (i + 1)) := by
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ flood F E n, ∀ i < n, x ∉ flood F E i := by
      rcases n with _ | n
      · exact ⟨_, h00 0, fun i hi => by omega⟩
      · obtain ⟨x, h1, h2⟩ := hnew n (by omega)
        exact ⟨x, h1, fun i hi h => h2 (flood_mono F E (by omega) h)⟩
    obtain ⟨c, -, c2, c3, c4⟩ := water_route F E (n + 1) hE n (by omega) x hx hx'
    exact ⟨c, c2, c3, c4⟩
  have cC : ∀ i ≤ n, c i ∈ C := fun i hi => hFC i hi (c2 i hi)
  have htime : ∀ i ≤ n, ∀ j, c i ∈ flood F E j → i ≤ j := fun i hi j h => by
    by_contra hc; exact c3 i hi j (by omega) h
  have hdist : ∀ u ∈ dirs, ∀ a b, a ≤ b → b ≤ n → |dot u (c b) - dot u (c a)| ≤ (b : ℤ) - a := by
    intro u hu a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; simp
    | succ b hab ih =>
      intro hb
      have h1 := ih (by omega)
      have h2 := (dot_near hu (c4 b (by omega))).1
      rw [abs_le] at *
      push_cast
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hu0 : ∀ u ∈ dirs, u ≠ 0 := by
    intro u hu
    rcases (dirs_iff u).mp hu with rfl | rfl | rfl | rfl <;> simp
  -- rays
  have hray : ∀ x : ℕ × (ℤ × ℤ), ∃ t : ℕ, x.1 ≤ n → x.2 ∈ dirs →
      (∀ r ≤ t, c x.1 + (r : ℤ) • x.2 ∈ C) ∧ c x.1 + ((t + 1 : ℕ) : ℤ) • x.2 ∉ C := by
    intro x
    by_cases h : x.1 ≤ n ∧ x.2 ∈ dirs
    · obtain ⟨t, ht⟩ := leaves C hC (c x.1) x.2 (hu0 _ h.2) (cC _ h.1)
      exact ⟨t, fun _ _ => ht⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose T hT using hray
  have hsucc : ∀ (p u : ℤ × ℤ) (t : ℕ), p + ((t + 1 : ℕ) : ℤ) • u = p + (t : ℤ) • u + u := by
    intro p u t; push_cast; rw [add_smul, one_smul, add_assoc]
  let bad : Finset (ℕ × (ℤ × ℤ)) := (range n).image (fun i => (i, c (i + 1) - c i)) ∪
    (range n).image (fun i => (i + 1, c i - c (i + 1)))
  let R : Finset (ℕ × (ℤ × ℤ)) := ((range (n + 1)) ×ˢ dirs) \ bad
  have hbad : #bad ≤ 2 * n := by
    refine (card_union_le _ _).trans ?_
    have h1 := card_image_le (s := range n) (f := fun i => (i, c (i + 1) - c i))
    have h2 := card_image_le (s := range n) (f := fun i => (i + 1, c i - c (i + 1)))
    rw [card_range] at h1 h2
    omega
  have hR : 2 * n + 4 ≤ #R := by
    have h1 := le_card_sdiff bad ((range (n + 1)) ×ˢ dirs)
    rw [card_product, card_range, show #dirs = 4 by decide] at h1
    change _ ≤ #R at h1
    omega
  let hit : ℕ × (ℤ × ℤ) → Sym2 (ℤ × ℤ) := fun x =>
    wall (c x.1 + (T x : ℤ) • x.2) (c x.1 + ((T x + 1 : ℕ) : ℤ) • x.2)
  have hnh : ∀ x ∈ R, Near (c x.1 + (T x : ℤ) • x.2) (c x.1 + ((T x + 1 : ℕ) : ℤ) • x.2) := by
    intro x hx
    have := (mem_product.mp (mem_sdiff.mp hx).1).2
    rw [hsucc]; exact near_dir this
  have hTR : ∀ x ∈ R, x.1 ≤ n ∧ x.2 ∈ dirs ∧
      (∀ r ≤ T x, c x.1 + (r : ℤ) • x.2 ∈ C) ∧ c x.1 + ((T x + 1 : ℕ) : ℤ) • x.2 ∉ C := by
    intro x hx
    have h := mem_product.mp (mem_sdiff.mp hx).1
    have h1 : x.1 ≤ n := by have := mem_range.mp h.1; omega
    exact ⟨h1, h.2, hT x h1 h.2⟩
  have hmaps : ∀ x ∈ R, hit x ∈ E (n + 1) := by
    intro x hx
    obtain ⟨-, -, h1, h2⟩ := hTR x hx
    exact (hCw _ _ (hnh x hx)).mpr fun h => h2 (h.mp (h1 _ le_rfl))
  -- the main point: no wall is hit by two rays
  have hone : ∀ x ∈ R, ∀ y ∈ R, hit x = hit y → T y ≤ T x → x = y := by
    rintro ⟨i, u⟩ hx ⟨j, v⟩ hy he hle
    obtain ⟨hi, hu, x1, x2⟩ := hTR _ hx
    obtain ⟨hj, hv, y1, y2⟩ := hTR _ hy
    generalize hTx : T (i, u) = tx at *
    generalize hTy : T (j, v) = ty at *
    simp only at hi hu x1 x2 hj hv y1 y2
    have he' : c i + (tx : ℤ) • u = c j + (ty : ℤ) • v ∧
        c i + ((tx + 1 : ℕ) : ℤ) • u = c j + ((ty + 1 : ℕ) : ℤ) • v := by
      have h1 := hnh _ hx
      have h2 := hnh _ hy
      simp only [hit, hTx, hTy] at he h1 h2
      rcases wall_inj h1 h2 he with h | h
      · exact h
      · exact absurd (h.2 ▸ y1 _ le_rfl) x2
    obtain ⟨e1, e2⟩ := he'
    have huv : u = v := by
      rw [hsucc, hsucc, e1] at e2
      exact add_left_cancel e2
    subst huv
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
    have ecj : c j = c i + (r : ℤ) • u := by
      push_cast at e1
      rw [add_smul, add_comm ((ty : ℤ) • u), ← add_assoc] at e1
      exact (add_right_cancel e1).symm
    have hdot : dot u (c j) = dot u (c i) + r := by rw [ecj, dot_move hu]
    -- the water can go straight
    have go1 : ∀ s ≤ r, i + s ≤ n → c i + (s : ℤ) • u ∈ flood F E (i + s) := by
      intro s
      induction s with
      | zero => intro _ _; simpa using c2 i hi
      | succ s ih =>
        intro hs hs'
        refine hflow (i + s) (by omega) _ (ih (by omega) (by omega)) _ (x1 (s + 1) (by omega)) ?_
        rw [hsucc]; exact near_dir hu
    have go2 : ∀ s ≤ r, j + s ≤ n → c i + ((r - s : ℕ) : ℤ) • u ∈ flood F E (j + s) := by
      intro s
      induction s with
      | zero => intro _ _; rw [Nat.sub_zero, ← ecj]; exact c2 j hj
      | succ s ih =>
        intro hs hs'
        refine hflow (j + s) (by omega) _ (ih (by omega) (by omega)) _ (x1 (r - (s + 1)) (by omega)) ?_
        have h := near_dir (p := c i + ((r - (s + 1) : ℕ) : ℤ) • u) hu
        rw [← hsucc, show r - (s + 1) + 1 = r - s by omega] at h
        exact h.symm
    have t1 : j ≤ i + r := by
      by_cases h : i + r ≤ n
      · exact htime j hj _ (by rw [ecj]; exact go1 r le_rfl h)
      · omega
    have t2 : i ≤ j + r := by
      by_cases h : j + r ≤ n
      · have := go2 r le_rfl h
        rw [Nat.sub_self, Nat.cast_zero, zero_smul, add_zero] at this
        exact htime i hi _ this
      · omega
    have hnb := (mem_sdiff.mp hx).2
    rcases lt_trichotomy i j with h | h | h
    · exfalso
      have d1 := hdist u hu i j h.le hj
      have d2 := hdist u hu (i + 1) j (by omega) hj
      have d3 := dot_near hu (c4 i (by omega))
      rw [abs_le] at d1 d2 d3
      push_cast at d2
      have e : c (i + 1) = c i + u := d3.2 (by linarith [d1.2, d2.2, d3.1.2, hdot, (by exact_mod_cast t1 : (j : ℤ) ≤ i + r)])
      refine hnb (mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr (by omega), ?_⟩))
      rw [e, add_sub_cancel_left]
    · rw [h]
    · exfalso
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have d1 := hdist u hu j (i + 1) h.le hi
      have d2 := hdist u hu j i (by omega) (by omega)
      have d3 := dot_near hu (c4 i (by omega)).symm
      rw [abs_le] at d1 d2 d3
      push_cast at d1 d2
      have t2' : ((i : ℤ) + 1) ≤ j + r := by exact_mod_cast t2
      have e : c i = c (i + 1) + u := d3.2 (by linarith [d1.1, d2.1, d3.1.2, hdot])
      refine hnb (mem_union_right _ (mem_image.mpr ⟨i, mem_range.mpr (by omega), ?_⟩))
      rw [e, add_sub_cancel_left]
  have hcard : #R ≤ #(E (n + 1)) := by
    refine card_le_card_of_injOn hit hmaps ?_
    intro x hx y hy he
    rcases le_total (T y) (T x) with h | h
    · exact hone x hx y hy he h
    · exact (hone y hy x hx he.symm h).symm
  have h1 := (hstep n (by omega)).2.2
  have h2 : ((2 * n + 4 : ℕ) : ℝ) ≤ (#(E (n + 1)) : ℝ) := by exact_mod_cast hR.trans hcard
  have h3 : α * ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)
  push_cast at h1 h2 h3
  linarith

/-! ### α > 2 is enough -/

lemma walls_inj {A : ℕ → ℤ × ℤ} {k : ℕ} (hA : IsRoute A k) (hk : 3 ≤ k) {i j : ℕ} (hi : i < k)
    (hj : j < k) (e : s(A i, A (i + 1)) = s(A j, A (j + 1))) : i = j := by
  have h := hA.2
  rcases Sym2.eq_iff.mp e with ⟨h1, -⟩ | ⟨h1, h2⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h3 | h3
    · have := h _ _ h3 (by omega) h1; omega
    · have := h _ _ h3 (by omega) h1.symm; omega
  · have a1 : i = j + 1 ∨ (i = 0 ∧ j + 1 = k) := by
      by_contra hne
      push Not at hne
      rcases lt_or_gt_of_ne hne.1 with h3 | h3
      · have := h _ _ h3 (by omega) h1; omega
      · have := h _ _ h3 (by omega) h1.symm; omega
    have a2 : j = i + 1 ∨ (j = 0 ∧ i + 1 = k) := by
      by_contra hne
      push Not at hne
      rcases lt_or_gt_of_ne hne.1 with h3 | h3
      · have := h _ _ h3 (by omega) h2.symm; omega
      · have := h _ _ h3 (by omega) h2; omega
    omega

/-- The rectangle |x| ≤ a, -p ≤ y ≤ d, walked from its lower left corner: up, right, down, left. -/
def rect (a d p : ℤ) (i : ℕ) : ℤ × ℤ :=
  if (i : ℤ) ≤ p + d + 1 then (-a, -p + i)
  else if (i : ℤ) ≤ p + d + 1 + (2 * a + 1) then (-a + (i - (p + d + 1)), d + 1)
  else if (i : ℤ) ≤ 2 * (p + d + 1) + (2 * a + 1) then (a + 1, d + 1 - (i - (p + d + 1) - (2 * a + 1)))
  else (a + 1 - (i - 2 * (p + d + 1) - (2 * a + 1)), -p)

lemma rect_route (a d p : ℕ) :
    IsRoute (rect a d p) (2 * (p + d + 1) + 2 * (2 * a + 1)) ∧
      rect a d p 0 = rect a d p (2 * (p + d + 1) + 2 * (2 * a + 1)) := by
  refine ⟨⟨fun i hi => ?_, fun i j hij hj h => ?_⟩, ?_⟩
  · unfold Near rect
    push_cast
    split_ifs <;> simp only [true_and, and_true] <;> omega
  · unfold rect at h
    push_cast at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  · unfold rect
    push_cast
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- Leaving the rectangle means to cross one of its walls; which one. -/
lemma rect_wall (a d p : ℕ) {c g : ℤ × ℤ} (hc : |c.1| ≤ a ∧ -(p : ℤ) ≤ c.2 ∧ c.2 ≤ d) (hn : Near c g)
    (hg : ¬ (|g.1| ≤ a ∧ -(p : ℤ) ≤ g.2 ∧ g.2 ≤ d)) :
    ∃ j < 2 * (p + d + 1) + 2 * (2 * a + 1), wall c g = s(rect a d p j, rect a d p (j + 1)) ∧
      ((c.2 = d ∧ (j : ℤ) = p + d + 1 + a + c.1) ∨ (c.1 = -a ∧ (j : ℤ) = c.2 + p) ∨
        (c.1 = a ∧ (j : ℤ) = p + d + 1 + (2 * a + 1) + d - c.2) ∨ c.2 = -p) := by
  obtain ⟨x, y⟩ := c
  obtain ⟨u, v⟩ := g
  unfold Near at hn
  simp only [abs_le] at hc hn hg ⊢
  have hcase : (y = d ∧ v = d + 1 ∧ u = x) ∨ (x = -a ∧ u = -a - 1 ∧ v = y) ∨
      (x = a ∧ u = a + 1 ∧ v = y) ∨ (y = -p ∧ v = -p - 1 ∧ u = x) := by omega
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨(p + d + 1 + a + u).toNat, by omega, ?_, Or.inl ⟨rfl, by omega⟩⟩
    have h : ((p + d + 1 + a + u).toNat : ℤ) = p + d + 1 + a + u := by omega
    unfold wall rect
    push_cast
    rw [h]
    split_ifs <;> simp only [Sym2.eq_iff, Prod.mk.injEq] <;> omega
  · refine ⟨(v + p).toNat, by omega, ?_, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
    have h : ((v + p).toNat : ℤ) = v + p := by omega
    unfold wall rect
    push_cast
    rw [h]
    split_ifs <;> simp only [Sym2.eq_iff, Prod.mk.injEq] <;> omega
  · refine ⟨(p + d + 1 + (2 * a + 1) + d - v).toNat, by omega, ?_, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
    have h : ((p + d + 1 + (2 * a + 1) + d - v).toNat : ℤ) = p + d + 1 + (2 * a + 1) + d - v := by omega
    unfold wall rect
    push_cast
    rw [h]
    split_ifs <;> simp only [Sym2.eq_iff, Prod.mk.injEq] <;> omega
  · refine ⟨(2 * (p + d + 1) + (2 * a + 1) + a - u).toNat, by omega, ?_, Or.inr (Or.inr (Or.inr rfl))⟩
    have h : ((2 * (p + d + 1) + (2 * a + 1) + a - u).toNat : ℤ) = 2 * (p + d + 1) + (2 * a + 1) + a - u := by omega
    unfold wall rect
    push_cast
    rw [h]
    split_ifs <;> simp only [Sym2.eq_iff, Prod.mk.injEq] <;> omega

lemma upper (α : ℝ) (hα : 2 < α) (F : Set (ℤ × ℤ)) (hF : F.Finite) : CanWin α F := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ c ∈ F, |c.1| + |c.2| ≤ d := by
    refine ⟨hF.toFinset.sup fun c => c.1.natAbs + c.2.natAbs, fun c hc => ?_⟩
    have := le_sup (f := fun c : ℤ × ℤ => c.1.natAbs + c.2.natAbs) (hF.mem_toFinset.mpr hc)
    beta_reduce at this
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast this
  have hα' : 0 < α - 2 := by linarith
  obtain ⟨N1, hN1⟩ := exists_nat_ge ((4 * d + 1 : ℝ) / (α - 2))
  rw [div_le_iff₀ hα'] at hN1
  obtain ⟨a, ha⟩ : ∃ a, a = d + N1 := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ := exists_nat_ge ((4 * a + 4 * d + 4 : ℝ) / (α - 2))
  rw [div_le_iff₀ hα'] at hN2
  obtain ⟨N, hN⟩ : ∃ N, N = N1 + 2 + N2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = d + N := ⟨_, rfl⟩
  obtain ⟨hR, hR0⟩ := rect_route a d p
  have hW := @rect_wall a d p
  generalize hA : rect a d p = A at *
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (p + d + 1) + 2 * (2 * a + 1) := ⟨_, rfl⟩
  rw [← hK] at hR hR0 hW
  obtain ⟨m, hm⟩ : ∃ m, m = p + d + 1 + a := ⟨_, rfl⟩
  obtain ⟨h, hh1, hh2⟩ : ∃ h : ℕ → ℕ, (∀ n ≤ N1, h n = n) ∧ ∀ n, N1 < n → h n = n + 2 * d + 1 :=
    ⟨fun n => if n ≤ N1 then n else n + 2 * d + 1, fun n hn => ite_eq_left hn,
      fun n hn => ite_eq_right (by omega)⟩
  have hhle : ∀ n, n ≤ h n ∧ h n ≤ n + 2 * d + 1 := fun n => by
    by_cases c : n ≤ N1
    · rw [hh1 n c]; omega
    · rw [hh2 n (by omega)]; omega
  have hhlt : ∀ n, h n < h (n + 1) := fun n => by
    by_cases c : n + 1 ≤ N1
    · rw [hh1 n (by omega), hh1 _ c]; omega
    · rw [hh2 (n + 1) (by omega)]; have := (hhle n).2; omega
  let E : ℕ → Finset (Sym2 (ℤ × ℤ)) := fun n =>
    if n < N then walls (fun i => A (m - (h n - 1) + i)) (2 * h n - 1) else walls A K
  have hE1 : ∀ n < N, E n = walls (fun i => A (m - (h n - 1) + i)) (2 * h n - 1) := fun n hn => ite_eq_left hn
  have hE2 : E N = walls A K := ite_eq_right (by omega)
  have hmem : ∀ n < N, ∀ e, e ∈ E n ↔ ∃ j, m - (h n - 1) ≤ j ∧ j < m + h n ∧ e = s(A j, A (j + 1)) := by
    intro n hn e
    have hb := hhle n
    rw [hE1 n hn]
    constructor
    · intro he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      have := mem_range.mp hi
      exact ⟨m - (h n - 1) + i, by omega, by omega, rfl⟩
    · rintro ⟨j, h1, h2, rfl⟩
      refine mem_image.mpr ⟨j - (m - (h n - 1)), mem_range.mpr (by omega), ?_⟩
      beta_reduce
      rw [show m - (h n - 1) + (j - (m - (h n - 1))) = j by omega,
        show m - (h n - 1) + (j - (m - (h n - 1)) + 1) = j + 1 by omega]
  have hmemN : ∀ j < K, s(A j, A (j + 1)) ∈ E N := fun j hj => by
    rw [hE2]; exact mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩
  have hcardw : ∀ (B : ℕ → ℤ × ℤ) k, #(walls B k) ≤ k := fun B k =>
    card_image_le.trans (card_range k).le
  -- where the water is
  have hin : ∀ n, n + 1 ≤ N → ∀ c ∈ flood F E n,
      (|c.1| ≤ a ∧ -(p : ℤ) ≤ c.2 ∧ c.2 ≤ d) ∧ |c.1| + |c.2| ≤ d + n := by
    intro n
    induction n with
    | zero =>
      intro _ c hc
      have h1 := hd c hc
      have h2 := abs_nonneg c.1
      have h3 := abs_nonneg c.2
      have h4 := neg_abs_le c.2
      have h5 := le_abs_self c.2
      push_cast
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> omega
    | succ n ih =>
      intro hn c hc
      rcases hc with hc | ⟨b, hb, hbc, hw⟩
      · obtain ⟨h1, h2⟩ := ih (by omega) c hc
        exact ⟨h1, by push_cast; linarith⟩
      · obtain ⟨h1, h2⟩ := ih (by omega) b hb
        have h3 : |c.1| + |c.2| ≤ d + ((n + 1 : ℕ) : ℤ) := by
          unfold Near at hbc
          push_cast
          rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h2 ⊢
          omega
        refine ⟨?_, h3⟩
        by_contra hout
        obtain ⟨j, hj, e, hloc⟩ := hW h1 hbc hout
        refine hw ((hmem (n + 1) (by omega) _).mpr ⟨j, ?_, ?_, e⟩)
        all_goals
          have hb := hhle (n + 1)
          rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h2
          by_cases c1 : n + 1 ≤ N1
          · rw [hh1 _ c1]; omega
          · rw [hh2 _ (by omega)]; omega
  refine ⟨N, by omega, E, ?_, ?_, ?_, ?_⟩
  · rw [hE1 0 (by omega), hh1 0 (by omega)]; rfl
  · intro n hn
    have hb := hhle n
    have hb' := hhle (n + 1)
    have hlt := hhlt n
    by_cases hn' : n + 1 < N
    · refine ⟨?_, ?_, ?_⟩
      · rw [ssubset_iff_subset_ne]
        refine ⟨fun e he => ?_, fun he => ?_⟩
        · obtain ⟨j, h1, h2, h3⟩ := (hmem n hn e).mp he
          exact (hmem (n + 1) hn' e).mpr ⟨j, by omega, by omega, h3⟩
        · have h1 := (hmem (n + 1) hn' _).mpr ⟨m + h (n + 1) - 1, by omega, by omega, rfl⟩
          rw [← he] at h1
          obtain ⟨j, h2, h3, h4⟩ := (hmem n hn _).mp h1
          have := walls_inj hR (by omega) (by omega) (by omega) h4
          omega
      · refine ⟨_, _, ⟨fun i hi => ?_, fun i j hij hj he => ?_⟩, hE1 (n + 1) hn'⟩
        · have := hR.1 (m - (h (n + 1) - 1) + i) (by omega)
          rwa [Nat.add_assoc] at this
        · have := hR.2 _ _ (by omega) (by omega) he
          omega
      · rw [hE1 (n + 1) hn']
        have h1 := hcardw (fun i => A (m - (h (n + 1) - 1) + i)) (2 * h (n + 1) - 1)
        have h2 : (#(walls (fun i => A (m - (h (n + 1) - 1) + i)) (2 * h (n + 1) - 1)) : ℝ) ≤
          ((2 * h (n + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        refine h2.trans ?_
        by_cases c : n + 1 ≤ N1
        · rw [hh1 _ c]
          have h3 : ((2 * (n + 1) - 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
            have : 2 * (n + 1) - 1 ≤ 2 * (n + 1) := by omega
            exact_mod_cast this
          exact h3.trans (mul_le_mul_of_nonneg_right hα.le (Nat.cast_nonneg _))
        · rw [hh2 _ (by omega)]
          have h3 : ((2 * (n + 1 + 2 * d + 1) - 1 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) + (4 * d + 1) := by
            rw [show 2 * (n + 1 + 2 * d + 1) - 1 = 2 * (n + 1) + (4 * d + 1) by omega]
            push_cast; ring
          have h4 : (N1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N1 ≤ n + 1)
          have h5 := mul_le_mul_of_nonneg_right h4 hα'.le
          rw [h3]; linarith
    · obtain rfl : N = n + 1 := by omega
      refine ⟨?_, ⟨A, K, hR, hE2⟩, ?_⟩
      · rw [ssubset_iff_subset_ne]
        refine ⟨fun e he => ?_, fun he => ?_⟩
        · obtain ⟨j, h1, h2, h3⟩ := (hmem n hn e).mp he
          rw [h3]; exact hmemN j (by omega)
        · have h1 := hmemN 0 (by omega)
          rw [← he] at h1
          obtain ⟨j, h2, h3, h4⟩ := (hmem n hn _).mp h1
          have := walls_inj hR (by omega) (by omega) (by omega) h4
          omega
      · rw [hE2]
        have h1 : (#(walls A K) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcardw A K
        refine h1.trans ?_
        have h2 : K = 2 * (n + 1) + (4 * a + 4 * d + 4) := by omega
        have h3 : (K : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) + (4 * a + 4 * d + 4) := by
          rw [h2]; push_cast; ring
        have h4 : (N2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N2 ≤ n + 1)
        have h5 := mul_le_mul_of_nonneg_right h4 hα'.le
        rw [h3]; linarith
  · exact ⟨A, K, by omega, hR, hR0, hE2⟩
  · intro c hc
    have h1 := (hin (N - 1) (by omega) c hc).1
    refine Set.Finite.subset ((Icc (-(a : ℤ)) a) ×ˢ (Icc (-(p : ℤ)) d)).finite_toSet ?_
    intro g hg
    have h2 : |g.1| ≤ a ∧ -(p : ℤ) ≤ g.2 ∧ g.2 ≤ d := by
      have hg' : Relation.ReflTransGen (Open (E N)) c g := hg
      clear hg
      induction hg' with
      | refl => exact h1
      | tail _ hbg ih =>
        by_contra hout
        obtain ⟨j, hj, e, -⟩ := hW ih hbg.1 hout
        exact hbg.2 (by rw [e]; exact hmemN j hj)
    rw [mem_coe, mem_product, mem_Icc, mem_Icc]
    rw [abs_le] at h2
    exact ⟨h2.1, h2.2⟩

/-- USA TST 2020 Problem 3. Let α ≥ 1. Hephaestus can stop the flood for every finite set of initial
cells exactly when α > 2.

The game: Poseidon chooses a finite set F of cells (he has no other choice in the game, so
"no matter how Poseidon chooses" is "for every F", and Hephaestus may choose all his turns knowing F).
On turn n Hephaestus extends his levee E (n-1) to a levee E n by one or more walls, with total length
at most α n; a levee is a set of walls A_0A_1, …, A_(k-1)A_k with lattice points A_i pairwise distinct
except possibly A_0 = A_k. Then every cell next to a flooded cell without a wall of E n between them
is flooded. Hephaestus wins if after some turn N the levee is a closed loop with all flooded cells in
its interior. The interior is formed by the cells from which only finitely many cells can be reached
without crossing a wall. A closed loop cannot be extended, so the game ends there. The length of a
levee is its number of walls. -/
theorem tst2020_p3 (α : ℝ) (_hα : 1 ≤ α) :
    (∀ F : Set (ℤ × ℤ), F.Finite → CanWin α F) ↔ 2 < α := by
  constructor
  · intro h
    by_contra hc
    exact lower α (not_lt.mp hc) (h _ (Set.finite_singleton _))
  · exact fun h F hF => upper α h F hF

#print axioms tst2020_p3
