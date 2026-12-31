import Mathlib

open Finset

/-- A list x 0, x 1, … of positive numbers whose jumps (2k steps forward, k up) have k ≤ K
cannot exist, if equal entries have equal continuations. -/
lemma too_slow (x : ℕ → ℕ) (K : ℕ) (pos : ∀ i, 1 ≤ x i)
    (shift : ∀ i j, x i = x j → ∀ t, x (i + t) = x (j + t))
    (jump : ∀ i, ∃ k, 1 ≤ k ∧ k ≤ K ∧ x (i + 2 * k) = x i + k) : False := by
  -- step 1: no number appears twice
  have noRep : ∀ i j, i < j → x i ≠ x j := by
    intro i j hij h
    have back : ∀ t, ∃ s < j, x s = x t := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        by_cases ht : t < j
        · exact ⟨t, ht, rfl⟩
        · obtain ⟨s, h1, h2⟩ := ih (i + (t - j)) (by omega)
          refine ⟨s, h1, h2.trans ?_⟩
          rw [shift i j h (t - j)]; congr 1; omega
    obtain ⟨m, hm, hmax⟩ := exists_max_image (range j) x ⟨i, mem_range.mpr hij⟩
    obtain ⟨k, k1, -, hk⟩ := jump m
    obtain ⟨s, h1, h2⟩ := back (m + 2 * k)
    have := hmax s (mem_range.mpr h1)
    omega
  have inj : Function.Injective x := by
    intro i j h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd h (noRep i j h')
    · exact h'
    · exact absurd h.symm (noRep j i h')
  -- step 2: jumps keep the value y
  let y : ℕ → ℤ := fun i => 2 * x i - i
  have land : ∀ T d i, i ≤ T → T - i ≤ d → ∃ j, T < j ∧ j ≤ T + 2 * K ∧ y j = y i := by
    intro T d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi hd
      obtain ⟨k, k1, k2, hk⟩ := jump i
      have hy : y (i + 2 * k) = y i := by simp only [y, hk]; push_cast; ring
      by_cases h : T < i + 2 * k
      · exact ⟨_, h, by omega, hy⟩
      · obtain ⟨j, h1, h2, h3⟩ := ih (T - (i + 2 * k)) (by omega) (i + 2 * k) (by omega) le_rfl
        exact ⟨j, h1, h2, h3.trans hy⟩
  -- step 3: at most 2K lines
  have fin : (Set.range y).Finite := by
    by_contra inf
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq inf (2 * K + 1)
    have : ∀ v ∈ s, ∃ i, y i = v := fun v hv => hs hv
    choose! g hg using this
    have sub : s ⊆ (Ioc (s.sup g) (s.sup g + 2 * K)).image y := by
      intro v hv
      obtain ⟨j, h1, h2, h3⟩ := land (s.sup g) _ (g v) (le_sup hv) le_rfl
      exact mem_image.mpr ⟨j, mem_Ioc.mpr ⟨h1, h2⟩, h3.trans (hg v hv)⟩
    have := (card_le_card sub).trans card_image_le
    rw [hc, Nat.card_Ioc] at this
    omega
  -- step 4: count
  obtain ⟨C, hC⟩ := fin.bddAbove
  have hC' : ∀ i, 2 * (x i : ℤ) - i ≤ C := fun i => hC ⟨i, rfl⟩
  have maps : ∀ i ∈ range (C.toNat + 1), x i ∈ Icc 1 C.toNat := by
    intro i hi
    rw [mem_range] at hi
    have := hC' i
    have := pos i
    rw [mem_Icc]; omega
  have := card_le_card_of_injOn x maps inj.injOn
  rw [card_range, Nat.card_Icc] at this
  omega

/-- USA TST 2013 Problem 4. Let f map positive integers to positive integers such that for every n
there is a positive integer k with f^(2k)(n) = n + k, and let k n be the smallest such k (this is
what `IsLeast` says; it contains the existence). Then the numbers k 1, k 2, … are unbounded.
The theorem `tst2013_p4_example` below shows that such functions f exist. -/
theorem tst2013_p4 (f : ℕ+ → ℕ+) (k : ℕ+ → ℕ+)
    (hk : ∀ n : ℕ+, IsLeast {j : ℕ+ | f^[2 * (j : ℕ)] n = n + j} (k n)) :
    ∀ B : ℕ, ∃ n : ℕ+, B < (k n : ℕ) := by
  intro B
  by_contra hB
  push Not at hB
  refine too_slow (fun i => (f^[i] 1 : ℕ+)) B (fun i => (PNat.pos _ : 0 < _)) ?_ ?_
  · intro i j h t
    have h' : f^[i] 1 = f^[j] 1 := PNat.val_inj.mp h
    beta_reduce
    rw [add_comm i, add_comm j, Function.iterate_add_apply, Function.iterate_add_apply, h']
  · intro i
    refine ⟨k (f^[i] 1), (PNat.pos _ : 0 < _), hB _, ?_⟩
    have := (hk (f^[i] 1)).1
    simp only [Set.mem_ofPred_eq] at this
    beta_reduce
    rw [add_comm i, Function.iterate_add_apply, this, PNat.val_add]

/-- Finite pieces of a one-to-one list: pairs (place, number). -/
abbrev Piece : Type :=
  {F : Finset (ℕ × ℕ+) // ∀ a ∈ F, ∀ b ∈ F, a.1 = b.1 ↔ a.2 = b.2}

lemma Piece.add (F : Piece) (i : ℕ) (v : ℕ+) (hi : ∀ a ∈ F.1, a.1 ≠ i) (hv : ∀ a ∈ F.1, a.2 ≠ v) :
    ∃ G : Piece, F ≤ G ∧ (i, v) ∈ G.1 := by
  classical
  refine ⟨⟨insert (i, v) F.1, ?_⟩, subset_insert _ _, mem_insert_self _ _⟩
  intro a ha b hb
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · simp
  · exact ⟨fun h => absurd h.symm (hi b hb'), fun h => absurd h.symm (hv b hb')⟩
  · exact ⟨fun h => absurd h (hi a ha'), fun h => absurd h (hv a ha')⟩
  · exact F.2 a ha' b hb'

lemma Piece.place (F : Piece) (i : ℕ) : ∃ G : Piece, F ≤ G ∧ ∃ v, (i, v) ∈ G.1 := by
  classical
  by_cases h : ∃ v, (i, v) ∈ F.1
  · exact ⟨F, le_rfl, h⟩
  · obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (F.1.image Prod.snd)
    obtain ⟨G, h1, h2⟩ := F.add i v (fun a ha e => h ⟨a.2, by rw [← e]; exact ha⟩)
      (fun a ha e => hv (mem_image.mpr ⟨a, ha, e⟩))
    exact ⟨G, h1, v, h2⟩

lemma Piece.number (F : Piece) (v : ℕ+) : ∃ G : Piece, F ≤ G ∧ ∃ i, (i, v) ∈ G.1 := by
  classical
  by_cases h : ∃ i, (i, v) ∈ F.1
  · exact ⟨F, le_rfl, h⟩
  · obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (F.1.image Prod.fst)
    obtain ⟨G, h1, h2⟩ := F.add i v (fun a ha e => hi (mem_image.mpr ⟨a, ha, e⟩))
      (fun a ha e => h ⟨a.1, by rw [← e]; exact ha⟩)
    exact ⟨G, h1, i, h2⟩

lemma Piece.jump (F : Piece) (i : ℕ) (v : ℕ+) :
    ∃ G : Piece, F ≤ G ∧ ∃ k : ℕ+, (i + 2 * (k : ℕ), v + k) ∈ G.1 := by
  let B := F.1.sup fun a => a.1 + (a.2 : ℕ)
  have hB : ∀ a ∈ F.1, a.1 + (a.2 : ℕ) ≤ B := fun a ha =>
    le_sup (f := fun a : ℕ × ℕ+ => a.1 + (a.2 : ℕ)) ha
  obtain ⟨G, h1, h2⟩ := F.add (i + 2 * (B.succPNat : ℕ)) (v + B.succPNat)
    (fun a ha e => by have := hB a ha; rw [Nat.val_succPNat] at e; omega)
    (fun a ha e => by
      have := hB a ha
      have e' := congrArg (fun p : ℕ+ => (p : ℕ)) e
      beta_reduce at e'
      rw [PNat.val_add, Nat.val_succPNat] at e'
      omega)
  exact ⟨G, h1, _, h2⟩

/-- Functions as in the problem exist. -/
theorem tst2013_p4_example :
    ∃ f : ℕ+ → ℕ+, ∀ n : ℕ+, ∃ k : ℕ+, f^[2 * (k : ℕ)] n = n + k := by
  classical
  let D : ℕ ⊕ ℕ → Order.Cofinal Piece := fun t => match t with
    | Sum.inl i => ⟨{G | ∃ v, (i, v) ∈ G.1 ∧ ∃ k : ℕ+, (i + 2 * (k : ℕ), v + k) ∈ G.1}, fun F => by
        obtain ⟨G, h1, v, h2⟩ := F.place i
        obtain ⟨H, h3, k, h4⟩ := G.jump i v
        exact ⟨H, ⟨v, h3 h2, k, h4⟩, h1.trans h3⟩⟩
    | Sum.inr j => ⟨{G | ∃ i, (i, j.succPNat) ∈ G.1}, fun F => by
        obtain ⟨G, h1, h2⟩ := F.number j.succPNat
        exact ⟨G, h2, h1⟩⟩
  let I := Order.idealOfCofinals (⟨∅, by simp⟩ : Piece) D
  let R : ℕ → ℕ+ → Prop := fun i v => ∃ G ∈ I, (i, v) ∈ G.1
  have hR : ∀ i v j w, R i v → R j w → (i = j ↔ v = w) := by
    rintro i v j w ⟨G, hG, h1⟩ ⟨H, hH, h2⟩
    obtain ⟨L, -, h3, h4⟩ := I.directed G hG H hH
    exact L.2 _ (h3 h1) _ (h4 h2)
  have h1 : ∀ i, ∃ v, R i v ∧ ∃ k : ℕ+, R (i + 2 * (k : ℕ)) (v + k) := by
    intro i
    obtain ⟨G, ⟨v, a, k, b⟩, hG⟩ := Order.cofinal_meets_idealOfCofinals (⟨∅, by simp⟩ : Piece) D
      (Sum.inl i)
    exact ⟨v, ⟨G, hG, a⟩, k, G, hG, b⟩
  have h2 : ∀ v : ℕ+, ∃ i, R i v := by
    intro v
    obtain ⟨G, ⟨i, a⟩, hG⟩ := Order.cofinal_meets_idealOfCofinals (⟨∅, by simp⟩ : Piece) D
      (Sum.inr v.natPred)
    rw [PNat.succPNat_natPred] at a
    exact ⟨i, G, hG, a⟩
  choose x hx k hk using h1
  have bij : Function.Bijective x :=
    ⟨fun i j h => (hR _ _ _ _ (hx i) (hx j)).mpr h, fun v => by
      obtain ⟨i, hi⟩ := h2 v
      exact ⟨i, (hR _ _ _ _ (hx i) hi).mp rfl⟩⟩
  let e := Equiv.ofBijective x bij
  let f : ℕ+ → ℕ+ := fun n => x (e.symm n + 1)
  have hf : ∀ i, f (x i) = x (i + 1) := fun i => by
    have : e.symm (x i) = i := e.symm_apply_apply i
    simp only [f, this]
  have it : ∀ t i, f^[t] (x i) = x (i + t) := by
    intro t
    induction t with
    | zero => intro i; rfl
    | succ t ih => intro i; rw [Function.iterate_succ_apply', ih, hf]; rfl
  refine ⟨f, fun n => ?_⟩
  obtain ⟨i, rfl⟩ := bij.2 n
  exact ⟨k i, by rw [it]; exact (hR _ _ _ _ (hx _) (hk i)).mp rfl⟩

#print axioms tst2013_p4
