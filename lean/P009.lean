import Mathlib

open Finset

/-- The distance |x₁ - x₂| + |y₁ - y₂|. -/
def dist1 (A B : ℝ × ℝ) : ℝ := |A.1 - B.1| + |A.2 - B.2|

/-- If both x + y and x - y change by at most 1, then the distance is at most 1. -/
lemma small (a b : ℝ) (h1 : |a + b| ≤ 1) (h2 : |a - b| ≤ 1) : |a| + |b| ≤ 1 := by
  rw [abs_le] at h1 h2
  rcases abs_cases a with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases abs_cases b with ⟨f, -⟩ | ⟨f, -⟩ <;>
    rw [e, f] <;> linarith

/-- Conversely the distance bounds the change of any combination ±x ± y. -/
lemma two_box (a b : ℝ) (h : |a| + |b| ≤ 2) : |a + b| ≤ 2 ∧ |a - b| ≤ 2 :=
  ⟨(abs_add_le a b).trans h, (abs_sub a b).trans h⟩

/-- No five points are pairwise harmonic: a 2 × 2 square is cut into four unit squares. -/
lemma no_five {ι : Type*} (P : ι → ℝ × ℝ) (s : Finset ι) (hs : #s = 5)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 < dist1 (P i) (P j) ∧ dist1 (P i) (P j) ≤ 2) : False := by
  classical
  have hne : s.Nonempty := card_pos.mp (by omega)
  let u : ι → ℝ := fun i => (P i).1 + (P i).2
  let v : ι → ℝ := fun i => (P i).1 - (P i).2
  obtain ⟨a, ha, ha'⟩ := s.exists_min_image u hne
  obtain ⟨b, hb, hb'⟩ := s.exists_min_image v hne
  have hu : ∀ i ∈ s, u i ≤ u a + 2 := by
    intro i hi
    by_cases e : i = a
    · subst e; linarith
    · have := (two_box _ _ (h i hi a ha e).2).1
      rw [abs_le] at this
      simp only [u]; linarith [this.2]
  have hv : ∀ i ∈ s, v i ≤ v b + 2 := by
    intro i hi
    by_cases e : i = b
    · subst e; linarith
    · have := (two_box _ _ (h i hi b hb e).2).2
      rw [abs_le] at this
      simp only [v]; linarith [this.2]
  obtain ⟨i, hi, j, hj, hij, hf⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := s) (t := (univ : Finset (Bool × Bool)))
    (f := fun i => (decide (u i ≤ u a + 1), decide (v i ≤ v b + 1)))
    (by rw [hs]; decide) (fun _ _ => mem_coe.mpr (mem_univ _))
  simp only [Prod.mk.injEq, decide_eq_decide] at hf
  have a1 := ha' i hi
  have a2 := ha' j hj
  have a3 := hu i hi
  have a4 := hu j hj
  have b1 := hb' i hi
  have b2 := hb' j hj
  have b3 := hv i hi
  have b4 := hv j hj
  have c1 : |u i - u j| ≤ 1 := by
    rw [abs_le]
    by_cases c : u i ≤ u a + 1
    · have := hf.1.mp c; constructor <;> linarith
    · have : ¬ u j ≤ u a + 1 := fun h => c (hf.1.mpr h)
      constructor <;> linarith
  have c2 : |v i - v j| ≤ 1 := by
    rw [abs_le]
    by_cases c : v i ≤ v b + 1
    · have := hf.2.mp c; constructor <;> linarith
    · have : ¬ v j ≤ v b + 1 := fun h => c (hf.2.mpr h)
      constructor <;> linarith
  have := small ((P i).1 - (P j).1) ((P i).2 - (P j).2)
    (by convert c1 using 2; simp only [u]; ring) (by convert c2 using 2; simp only [v]; ring)
  exact absurd (h i hi j hj hij).1 (not_lt.mpr this)

/-- Four groups of 25 points. With u = x + y and v = x - y the groups sit at the corners of a
square of side 3/2, and the points of a group are moved by 1/100 in u. -/
noncomputable def groups (i : Fin 100) : ℝ × ℝ :=
  let u : ℝ := 3 / 2 * ((i : ℕ) % 2 : ℕ) + ((i : ℕ) / 4 : ℕ) / 100
  let v : ℝ := 3 / 2 * ((i : ℕ) / 2 % 2 : ℕ)
  ((u + v) / 2, (u - v) / 2)

lemma half_sum (p q : ℝ) : |(p + q) / 2| + |(p - q) / 2| = max |p| |q| := by
  rcases abs_cases p with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases abs_cases q with ⟨f, h'⟩ | ⟨f, h'⟩ <;>
    rw [e, f] <;> rcases abs_cases ((p + q) / 2) with ⟨g, h1⟩ | ⟨g, h1⟩ <;>
    rcases abs_cases ((p - q) / 2) with ⟨k, h2⟩ | ⟨k, h2⟩ <;> rw [g, k] <;>
    rw [max_def] <;> split_ifs <;> linarith

lemma corner (x x' y y' : ℕ) (hx : x = 0 ∨ x = 1) (hx' : x' = 0 ∨ x' = 1) (hy : y = 0 ∨ y = 1)
    (hy' : y' = 0 ∨ y' = 1) (t : ℝ) (ht : |t| ≤ 24 / 100) :
    (1 < max |3 / 2 * ((x : ℝ) - x') + t| |3 / 2 * ((y : ℝ) - y')| ∧
      max |3 / 2 * ((x : ℝ) - x') + t| |3 / 2 * ((y : ℝ) - y')| ≤ 2 ↔ ¬ (x = x' ∧ y = y')) ∧
    (max |3 / 2 * ((x : ℝ) - x') + t| |3 / 2 * ((y : ℝ) - y')| = 0 → x = x' ∧ y = y' ∧ t = 0) := by
  rw [abs_le] at ht
  have h1 : 1 < |3 / 2 + t| ∧ |3 / 2 + t| ≤ 2 := by
    rw [abs_of_pos (by linarith)]; constructor <;> linarith
  have h2 : 1 < |-(3 / 2) + t| ∧ |-(3 / 2) + t| ≤ 2 := by
    rw [abs_of_neg (by linarith)]; constructor <;> linarith
  have h3 : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h4 : |(3 / 2 : ℝ)| = 3 / 2 := abs_of_pos (by norm_num)
  have h5 : |t| = 0 → t = 0 := abs_eq_zero.mp
  constructor
  · rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> rcases hy with rfl | rfl <;>
      rcases hy' with rfl | rfl <;> norm_num [h4, lt_max_iff, max_le_iff] <;>
      first | linarith | (intro; linarith) | (constructor <;> first | linarith | (right; linarith) | (left; linarith))
  · intro h
    have m1 := le_max_left |3 / 2 * ((x : ℝ) - x') + t| |3 / 2 * ((y : ℝ) - y')|
    have m2 := le_max_right |3 / 2 * ((x : ℝ) - x') + t| |3 / 2 * ((y : ℝ) - y')|
    rw [h] at m1 m2
    have m1 := abs_eq_zero.mp (le_antisymm m1 (abs_nonneg _))
    have m2 := abs_eq_zero.mp (le_antisymm m2 (abs_nonneg _))
    have e1 : x = x' := by
      rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> first | rfl | (
        exfalso; push_cast at m1; linarith)
    have e2 : y = y' := by
      rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> first | rfl | (
        exfalso; push_cast at m2; linarith)
    refine ⟨e1, e2, ?_⟩
    rw [e1] at m1; linarith

lemma groups_dist (i j : Fin 100) :
    (1 < dist1 (groups i) (groups j) ∧ dist1 (groups i) (groups j) ≤ 2 ↔
      (i : ℕ) % 4 ≠ (j : ℕ) % 4) ∧ (dist1 (groups i) (groups j) = 0 → i = j) := by
  have hi : (i : ℕ) / 4 ≤ 24 := by omega
  have hj : (j : ℕ) / 4 ≤ 24 := by omega
  have hi' : (((i : ℕ) / 4 : ℕ) : ℝ) ≤ 24 := by exact_mod_cast hi
  have hj' : (((j : ℕ) / 4 : ℕ) : ℝ) ≤ 24 := by exact_mod_cast hj
  have hi0 : (0 : ℝ) ≤ (((i : ℕ) / 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (((j : ℕ) / 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : dist1 (groups i) (groups j) =
      max |3 / 2 * ((((i : ℕ) % 2 : ℕ) : ℝ) - ((j : ℕ) % 2 : ℕ)) +
        ((((i : ℕ) / 4 : ℕ) : ℝ) - ((j : ℕ) / 4 : ℕ)) / 100|
        |3 / 2 * ((((i : ℕ) / 2 % 2 : ℕ) : ℝ) - ((j : ℕ) / 2 % 2 : ℕ))| := by
    rw [← half_sum]
    unfold groups dist1
    congr 2 <;> ring
  obtain ⟨c1, c2⟩ := corner ((i : ℕ) % 2) ((j : ℕ) % 2) ((i : ℕ) / 2 % 2) ((j : ℕ) / 2 % 2)
    (by omega) (by omega) (by omega) (by omega)
    ((((i : ℕ) / 4 : ℕ) - ((j : ℕ) / 4 : ℕ) : ℝ) / 100)
    (by rw [abs_le]; constructor <;> linarith)
  rw [key]
  refine ⟨c1.trans (by omega), fun h => ?_⟩
  obtain ⟨d1, d2, d3⟩ := c2 h
  have d4 : (((i : ℕ) / 4 : ℕ) : ℝ) = (((j : ℕ) / 4 : ℕ) : ℝ) := by linarith
  have d5 : (i : ℕ) / 4 = (j : ℕ) / 4 := Nat.cast_injective d4
  rw [Fin.ext_iff]; omega

/-- USA TST 2008 Problem 3. For 100 different points P i of the plane, count the unordered pairs
(i < j) with 1 < d ≤ 2, where d is the distance |x₁ - x₂| + |y₁ - y₂|. The maximum is 3750. -/
theorem tst2008_p3 :
    IsGreatest {N : ℕ | ∃ P : Fin 100 → ℝ × ℝ, Function.Injective P ∧
      N = {p : Fin 100 × Fin 100 | p.1 < p.2 ∧ 1 < dist1 (P p.1) (P p.2) ∧
        dist1 (P p.1) (P p.2) ≤ 2}.ncard} 3750 := by
  classical
  constructor
  · refine ⟨groups, fun i j h => (groups_dist i j).2 (by rw [h]; simp [dist1]), ?_⟩
    have : {p : Fin 100 × Fin 100 | p.1 < p.2 ∧ 1 < dist1 (groups p.1) (groups p.2) ∧
        dist1 (groups p.1) (groups p.2) ≤ 2} =
        (({p : Fin 100 × Fin 100 | p.1 < p.2 ∧ (p.1 : ℕ) % 4 ≠ (p.2 : ℕ) % 4} : Finset _) :
          Set (Fin 100 × Fin 100)) := by
      ext p
      simp only [Set.mem_ofPred_eq, coe_filter, mem_univ, true_and, (groups_dist p.1 p.2).1]
    rw [this, Set.ncard_coe_finset]
    decide +kernel
  · intro N hN
    obtain ⟨P, -, rfl⟩ := hN
    have dsymm : ∀ A B, dist1 A B = dist1 B A := fun A B => by
      unfold dist1; rw [abs_sub_comm, abs_sub_comm A.2]
    let H : SimpleGraph (Fin 100) :=
      { Adj := fun i j => i ≠ j ∧ 1 < dist1 (P i) (P j) ∧ dist1 (P i) (P j) ≤ 2
        symm := ⟨fun i j h => ⟨h.1.symm, by rw [dsymm]; exact h.2⟩⟩
        loopless := ⟨fun i h => h.1 rfl⟩ }
    have hfree : H.CliqueFree (4 + 1) := by
      intro s hs
      rw [SimpleGraph.isNClique_iff] at hs
      exact no_five P s hs.2 fun i hi j hj hij => (hs.1 hi hj hij).2
    have hT := hfree.card_edgeFinset_le
    rw [Fintype.card_fin] at hT
    have hle : {p : Fin 100 × Fin 100 | p.1 < p.2 ∧ 1 < dist1 (P p.1) (P p.2) ∧
        dist1 (P p.1) (P p.2) ≤ 2}.ncard ≤ #H.edgeFinset := by
      rw [← Set.ncard_coe_finset H.edgeFinset]
      apply Set.ncard_le_ncard_of_injOn (fun p => s(p.1, p.2))
      · intro p hp
        rw [SimpleGraph.coe_edgeFinset, SimpleGraph.mem_edgeSet]
        exact ⟨ne_of_lt hp.1, hp.2⟩
      · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
        have h1 : a < b := hp.1
        have h2 : c < d := hq.1
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd h1 (not_lt.mpr h2.le)
    refine hle.trans (hT.trans ?_)
    rw [SimpleGraph.turanNumber_eq]
    decide

#print axioms tst2008_p3
