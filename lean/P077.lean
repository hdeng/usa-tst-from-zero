import Mathlib

open Finset

/-- A finite set `S` of teams is color-identifiable: each team in `S` can be assigned one of its
own colors `a i` such that no other team of `S` has that color. -/
def ColorIdentifiable {ι : Type} (team : ι → Finset ℕ) (S : Finset ι) : Prop :=
  ∃ a : ι → ℕ, ∀ i ∈ S, a i ∈ team i ∧ ∀ j ∈ S, j ≠ i → a i ∉ team j

/-- USA TST 2017 Problem 1. A league is a family of teams (any index type, so equal color sets and
even infinitely many teams are allowed), each with a set of at most t colors, such that exactly n
colors occur in total. The largest number g such that every such league has a color-identifiable
set of at least g teams is n / t rounded up. -/
theorem tst2017_p1 (n t : ℕ) (hn : 0 < n) (ht : 0 < t) :
    IsGreatest {g : ℕ | ∀ (ι : Type) (team : ι → Finset ℕ), (∀ i, #(team i) ≤ t) →
      (⋃ i, (team i : Set ℕ)).ncard = n → ∃ S : Finset ι, g ≤ #S ∧ ColorIdentifiable team S}
      ⌈(n : ℚ) / t⌉₊ := by
  classical
  have htq : (0 : ℚ) < t := by exact_mod_cast ht
  constructor
  · intro ι team hcard hunion
    have hfin : (⋃ i, (team i : Set ℕ)).Finite := by
      apply Set.finite_of_ncard_pos; omega
    -- some finite group of teams shows all colors
    have hex : ∃ c, ∃ S : Finset ι, #S = c ∧ ∀ x ∈ ⋃ i, (team i : Set ℕ), ∃ i ∈ S, x ∈ team i := by
      have : ∀ x ∈ ⋃ i, (team i : Set ℕ), ∃ i, x ∈ team i := by
        intro x hx; simpa using hx
      have hne : (⋃ i, (team i : Set ℕ)).Nonempty := by
        rw [← Set.ncard_pos hfin]; omega
      obtain ⟨x0, hx0⟩ := hne
      have : Nonempty ι := ⟨(this x0 hx0).choose⟩
      choose! g hg using ‹∀ x ∈ ⋃ i, (team i : Set ℕ), ∃ i, x ∈ team i›
      refine ⟨_, hfin.toFinset.image g, rfl, fun x hx => ⟨g x, ?_, hg x hx⟩⟩
      exact mem_image_of_mem _ (hfin.mem_toFinset.mpr hx)
    -- take a smallest one
    obtain ⟨S, hS, hcov⟩ := Nat.find_spec hex
    have hmin : ∀ i ∈ S, ∃ x ∈ team i, ∀ j ∈ S, j ≠ i → x ∉ team j := by
      intro i hi
      by_contra hc
      push Not at hc
      apply Nat.find_min hex (m := #(S.erase i)) (by rw [← hS]; exact card_erase_lt_of_mem hi)
      refine ⟨_, rfl, fun x hx => ?_⟩
      obtain ⟨j, hj, hxj⟩ := hcov x hx
      by_cases hji : j = i
      · subst hji
        obtain ⟨l, hl, hlj, hxl⟩ := hc x hxj
        exact ⟨l, mem_erase.mpr ⟨hlj, hl⟩, hxl⟩
      · exact ⟨j, mem_erase.mpr ⟨hji, hj⟩, hxj⟩
    choose! a ha1 ha2 using hmin
    refine ⟨S, ?_, a, fun i hi => ⟨ha1 i hi, ha2 i hi⟩⟩
    rw [Nat.ceil_le, div_le_iff₀ htq]
    have h1 : hfin.toFinset ⊆ S.biUnion team := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      obtain ⟨i, hi, hxi⟩ := hcov x hx
      exact mem_biUnion.mpr ⟨i, hi, hxi⟩
    have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul S team t fun i _ => hcard i)
    rw [← Set.ncard_eq_toFinset_card _ hfin, hunion] at h2
    exact_mod_cast h2
  · intro g hg
    -- split the colors 0, …, n - 1 into groups of t
    obtain ⟨S, hS, -⟩ := hg (Fin ⌈(n : ℚ) / t⌉₊) (fun i => {x ∈ range n | x / t = i}) (by
      intro i
      have : {x ∈ range n | x / t = i} ⊆ Ico (t * i) (t * i + t) := by
        intro x hx
        rw [mem_filter] at hx
        rw [mem_Ico]
        have h1 := Nat.div_add_mod x t
        have h2 := Nat.mod_lt x ht
        rw [hx.2] at h1
        omega
      have := card_le_card this
      rw [Nat.card_Ico] at this
      omega) (by
      have : (⋃ i : Fin ⌈(n : ℚ) / t⌉₊, (({x ∈ range n | x / t = i} : Finset ℕ) : Set ℕ))
          = (range n : Set ℕ) := by
        ext x
        simp only [Set.mem_iUnion, coe_filter, Set.mem_ofPred_eq, coe_range, Set.mem_Iio, mem_range]
        constructor
        · rintro ⟨i, h, -⟩; exact h
        · intro hx
          refine ⟨⟨x / t, ?_⟩, hx, rfl⟩
          rw [Nat.lt_ceil]
          calc ((x / t : ℕ) : ℚ) ≤ (x : ℚ) / t := Nat.cast_div_le
            _ < n / t := by gcongr
      rw [this, Set.ncard_coe_finset, card_range])
    exact hS.trans (by simpa using card_le_univ S)

#print axioms tst2017_p1
