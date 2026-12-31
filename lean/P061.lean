import Mathlib

open Finset

/-- USA TST 2014 Problem 3. Let n be an even positive integer and let G be a simple graph on n
vertices with exactly n²/4 edges (written as 4 · |E| = n², which is the same because n is even).
An unordered pair of distinct vertices {x, y} is amicable if x and y have a common neighbor z.
Then G has at least 2 · C(n/2, 2) amicable pairs. -/
theorem tst2014_p3 {V : Type*} [Fintype V] (n : ℕ) (hn : 0 < n) (heven : Even n)
    (hV : Fintype.card V = n) (G : SimpleGraph V) (hE : 4 * G.edgeSet.ncard = n ^ 2) :
    2 * (n / 2).choose 2 ≤
      {e : Sym2 V | ∃ x y, x ≠ y ∧ e = s(x, y) ∧ ∃ z, G.Adj x z ∧ G.Adj y z}.ncard := by
  classical
  -- the graph whose edges are the amicable pairs
  let H : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ ∃ z, G.Adj x z ∧ G.Adj y z
      symm := ⟨fun x y ⟨h, z, h1, h2⟩ => ⟨h.symm, z, h2, h1⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hset : {e : Sym2 V | ∃ x y, x ≠ y ∧ e = s(x, y) ∧ ∃ z, G.Adj x z ∧ G.Adj y z}
      = H.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨x, y, hxy, he, hz⟩
        have : H.Adj x y := ⟨hxy, hz⟩
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact this
        · exact this.symm
      · rintro ⟨h, hz⟩
        exact ⟨a, b, h, rfl, hz⟩
  have hHc : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hGc : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hset, hHc]
  rw [hGc] at hE
  -- a neighbor z of v makes v amicable with every other neighbor of z
  have h1 : ∀ v z, G.Adj v z → (G.degree z : ℚ) ≤ H.degree v + 1 := by
    intro v z hvz
    have : G.neighborFinset z ⊆ insert v (H.neighborFinset v) := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rw [mem_insert, SimpleGraph.mem_neighborFinset]
      by_cases h : w = v
      · exact Or.inl h
      · exact Or.inr ⟨fun h' => h h'.symm, z, hvz, hw.symm⟩
    have h := (card_le_card this).trans (card_insert_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at h
    exact_mod_cast h
  -- so the average neighbor degree is at most the number of amicable pairs at v, plus one
  have h2 : ∀ v, ∑ w, (if G.Adj v w then (G.degree w : ℚ) / G.degree v else 0)
      ≤ H.degree v + 1 := by
    intro v
    rw [← sum_filter]
    have hf : (univ.filter fun w => G.Adj v w) = G.neighborFinset v := by
      ext w; simp
    rw [hf, ← sum_div]
    by_cases hd : G.degree v = 0
    · rw [hd]; simp; positivity
    · have hd' : (0 : ℚ) < G.degree v := by exact_mod_cast Nat.pos_of_ne_zero hd
      rw [div_le_iff₀ hd']
      calc ∑ w ∈ G.neighborFinset v, (G.degree w : ℚ)
          ≤ ∑ w ∈ G.neighborFinset v, ((H.degree v : ℚ) + 1) :=
            sum_le_sum fun w hw => h1 v w ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
        _ = ((H.degree v : ℚ) + 1) * G.degree v := by
            rw [sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]; ring
  -- each edge contributes x/y + y/x ≥ 2
  have h3 : ∀ v w, (if G.Adj v w then (2 : ℚ) else 0) ≤
      (if G.Adj v w then (G.degree w : ℚ) / G.degree v else 0)
      + (if G.Adj w v then (G.degree v : ℚ) / G.degree w else 0) := by
    intro v w
    by_cases h : G.Adj v w
    · have h' := h.symm
      simp only [h, h', ite_true]
      have a : (0 : ℚ) < G.degree v := by
        exact_mod_cast (G.degree_pos_iff_exists_adj v).mpr ⟨w, h⟩
      have b : (0 : ℚ) < G.degree w := by
        exact_mod_cast (G.degree_pos_iff_exists_adj w).mpr ⟨v, h'⟩
      rw [div_add_div _ _ a.ne' b.ne', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((G.degree v : ℚ) - G.degree w)]
    · have h' : ¬ G.Adj w v := fun h' => h h'.symm
      simp [h, h']
  have h4 : ∑ v, ∑ w, (if G.Adj v w then (2 : ℚ) else 0) = 4 * #G.edgeFinset := by
    have : ∀ v, ∑ w, (if G.Adj v w then (2 : ℚ) else 0) = 2 * G.degree v := by
      intro v
      rw [← sum_filter, sum_const, ← SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.neighborFinset_eq_filter, nsmul_eq_mul]
      ring
    simp only [this]
    rw [← mul_sum, ← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
    push_cast; ring
  have h5 : ∑ v, ((H.degree v : ℚ) + 1) = 2 * #H.edgeFinset + n := by
    rw [sum_add_distrib, ← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp [hV]
  have h6 : (4 : ℚ) * #G.edgeFinset ≤ 2 * (2 * #H.edgeFinset + n) := by
    rw [← h4, ← h5, two_mul]
    calc ∑ v, ∑ w, (if G.Adj v w then (2 : ℚ) else 0)
        ≤ ∑ v, ∑ w, ((if G.Adj v w then (G.degree w : ℚ) / G.degree v else 0)
          + (if G.Adj w v then (G.degree v : ℚ) / G.degree w else 0)) :=
          sum_le_sum fun v _ => sum_le_sum fun w _ => h3 v w
      _ = ∑ v, ∑ w, (if G.Adj v w then (G.degree w : ℚ) / G.degree v else 0)
          + ∑ v, ∑ w, (if G.Adj v w then (G.degree w : ℚ) / G.degree v else 0) := by
          simp only [sum_add_distrib]
          congr 1
          exact sum_comm
      _ ≤ _ := add_le_add (sum_le_sum fun v _ => h2 v) (sum_le_sum fun v _ => h2 v)
  have h7 : 4 * #G.edgeFinset ≤ 2 * (2 * #H.edgeFinset + n) := by exact_mod_cast h6
  obtain ⟨m, rfl⟩ := heven
  have e : (m + m) / 2 = m := by omega
  rw [e]
  rcases m with _ | m
  · omega
  · have hc : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd)
    rw [hc]
    nlinarith

#print axioms tst2014_p3
