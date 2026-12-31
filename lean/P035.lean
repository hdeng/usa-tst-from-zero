import Mathlib

open Finset

/-- Directions along pairs. `r × Bool` are the two ends of a road r, and μ pairs some of the ends
(an end with μ e = e is not paired). Then every road can be directed, that is, every end gets a
sign (true: the road enters there) with different signs at the two ends of a road, such that the
two ends of every pair get different signs. By induction on the number of roads. -/
lemma direct {R : Type*} [DecidableEq R] : ∀ (S : Finset R) (μ : R × Bool → R × Bool),
    (∀ e, e.1 ∈ S → (μ e).1 ∈ S) → (∀ e, e.1 ∈ S → μ (μ e) = e) →
    ∃ c : R × Bool → Bool, (∀ r ∈ S, c (r, true) = !c (r, false)) ∧
      ∀ e, e.1 ∈ S → μ e ≠ e → c (μ e) = !c e := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro μ _ _; exact ⟨fun _ => true, by simp, by simp⟩
  | insert r S hr ih =>
    intro μ hS hμ
    have hflip : ∀ e : R × Bool, e.1 = r → e = (r, true) ∨ e = (r, false) := by
      rintro ⟨a, b⟩ rfl; cases b <;> simp
    have hmem : ∀ e : R × Bool, e.1 ∈ S → e.1 ∈ insert r S := fun e h => mem_insert_of_mem h
    -- ends whose partner lies on r are joined to each other
    let ν : R × Bool → R × Bool := fun e =>
      if (μ e).1 = r then
        (if (μ ((μ e).1, !(μ e).2)).1 = r then e else μ ((μ e).1, !(μ e).2))
      else μ e
    have h1 : ∀ e, e.1 ∈ S → (ν e).1 ∈ S := by
      intro e he
      simp only [ν]
      split_ifs with a b
      · exact he
      · have := hS ((μ e).1, !(μ e).2) (by simp only; rw [a]; exact mem_insert_self _ _)
        exact (mem_insert.mp this).resolve_left b
      · exact (mem_insert.mp (hS e (hmem e he))).resolve_left a
    have hfix : ∀ e : R × Bool, e.1 ∈ S → e.1 ≠ r := fun e he h => hr (h ▸ he)
    have h2 : ∀ e, e.1 ∈ S → ν (ν e) = e := by
      intro e he
      have ee := hμ e (hmem e he)
      have hne := hfix e he
      by_cases a : (μ e).1 = r
      · by_cases b : (μ ((μ e).1, !(μ e).2)).1 = r
        · have : ν e = e := by simp only [ν]; rw [ite_eq_left a, ite_eq_left b]
          rw [this, this]
        · have e1 : ν e = μ ((μ e).1, !(μ e).2) := by simp only [ν]; rw [ite_eq_left a, ite_eq_right b]
          have e2 : μ (ν e) = ((μ e).1, !(μ e).2) := by
            rw [e1]; exact hμ _ (by simp only; rw [a]; exact mem_insert_self _ _)
          have e3 : μ ((μ (ν e)).1, !(μ (ν e)).2) = e := by
            rw [e2]; simp only [Bool.not_not]; exact ee
          change (if (μ (ν e)).1 = r then (if (μ ((μ (ν e)).1, !(μ (ν e)).2)).1 = r then ν e
            else μ ((μ (ν e)).1, !(μ (ν e)).2)) else μ (ν e)) = e
          rw [e3, ite_eq_right hne, ite_eq_left]
          rw [e2]; exact a
      · have e1 : ν e = μ e := by simp only [ν]; rw [ite_eq_right a]
        have e2 : ν (μ e) = μ (μ e) := by
          simp only [ν]; rw [ite_eq_right (by rw [ee]; exact hne)]
        rw [e1, e2, ee]
    obtain ⟨c, c1, c2⟩ := ih ν h1 h2
    -- the direction of r
    let s : Bool :=
      if (μ (r, true)).1 = r then (if (μ (r, false)).1 = r then true else c (μ (r, false)))
      else !c (μ (r, true))
    refine ⟨fun e => if e.1 = r then (if e.2 then s else !s) else c e, ?_, ?_⟩
    · intro x hx
      by_cases h : x = r
      · simp [h]
      · have := c1 x ((mem_insert.mp hx).resolve_left h)
        simpa [h] using this
    · have rT := hS (r, true) (mem_insert_self _ _)
      have rF := hS (r, false) (mem_insert_self _ _)
      have iT := hμ (r, true) (mem_insert_self _ _)
      have iF := hμ (r, false) (mem_insert_self _ _)
      -- partner of the end (r, true) off r
      have kT : (μ (r, true)).1 ≠ r → c (μ (r, true)) = !s := by
        intro h; simp only [s]; rw [ite_eq_right h, Bool.not_not]
      have kF : (μ (r, false)).1 ≠ r → c (μ (r, false)) = s := by
        intro h
        by_cases h' : (μ (r, true)).1 = r
        · simp only [s]; rw [ite_eq_left h', ite_eq_right h]
        · -- the two partners are joined in ν
          have hin : (μ (r, true)).1 ∈ S := (mem_insert.mp rT).resolve_left h'
          have e1 : ν (μ (r, true)) = μ (r, false) := by
            simp only [ν]; rw [iT]; simp only [Bool.not_true]
            rw [ite_true, ite_eq_right h]
          have hne : ν (μ (r, true)) ≠ μ (r, true) := by
            rw [e1]; intro h3
            have := congrArg μ h3
            rw [iT, iF] at this
            simp at this
          have := c2 _ hin hne
          rw [e1] at this
          rw [this, kT h', Bool.not_not]
      intro e he hne
      by_cases her : e.1 = r
      · rcases hflip e her with rfl | rfl
        · by_cases h : (μ (r, true)).1 = r
          · rcases hflip _ h with h3 | h3
            · exact absurd h3 hne
            · rw [h3]; simp
          · simp only [h, ite_false, ite_true]; exact kT h
        · by_cases h : (μ (r, false)).1 = r
          · rcases hflip _ h with h3 | h3
            · rw [h3]; simp
            · exact absurd h3 hne
          · simp only [h, ite_false, ite_true, Bool.false_eq_true, Bool.not_not]; exact kF h
      · have heS := (mem_insert.mp he).resolve_left her
        have ee := hμ e he
        by_cases h : (μ e).1 = r
        · simp only [h, her, ite_true, ite_false]
          rcases hflip _ h with h3 | h3
          · have h4 : e = μ (r, true) := by rw [← h3, ee]
            have := kT (by rw [← h4]; exact her)
            rw [← h4] at this
            rw [h3, this]; simp
          · have h4 : e = μ (r, false) := by rw [← h3, ee]
            have := kF (by rw [← h4]; exact her)
            rw [← h4] at this
            rw [h3, this]; simp
        · simp only [h, her, ite_false]
          have e1 : ν e = μ e := by simp only [ν]; rw [ite_eq_right h]
          have := c2 e heS (by rw [e1]; exact hne)
          rwa [e1] at this

/-- The pairs at one city. A is the set of road ends there and w their capacities. Ends of equal
capacity are paired as long as possible; then at most one end of capacity 2 is left, and it is
paired with the last end of capacity 1. If the signs in every pair differ, the balance is ±1. -/
lemma pairs {E : Type*} [DecidableEq E] (w : E → ℕ) : ∀ (n : ℕ) (A : Finset E), #A = n →
    (∀ e ∈ A, w e = 1 ∨ w e = 2) → (∑ e ∈ A, w e) % 2 = 1 →
    ∃ μ : E → E, (∀ e ∈ A, μ e ∈ A) ∧ (∀ e ∈ A, μ (μ e) = e) ∧
      ∀ c : E → Bool, (∀ e ∈ A, μ e ≠ e → c (μ e) = !c e) →
        |∑ e ∈ A, (if c e then (w e : ℤ) else -(w e : ℤ))| = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA hw hodd
    by_cases h : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ w x = w y
    · obtain ⟨x, hx, y, hy, hxy, hwxy⟩ := h
      have hy' : y ∈ A.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
      have s1 := fun f : E → ℕ => sum_erase_add A f hx
      have s2 := fun f : E → ℕ => sum_erase_add (A.erase x) f hy'
      obtain ⟨μ, m1, m2, m3⟩ := ih #((A.erase x).erase y)
        (by rw [card_erase_of_mem hy', card_erase_of_mem hx]
            have : 0 < #A := card_pos.mpr ⟨x, hx⟩
            omega) _ rfl
        (fun e he => hw e (mem_of_mem_erase (mem_of_mem_erase he)))
        (by have h1 := s1 w; have h2 := s2 w; omega)
      have hin : ∀ e, e ≠ x → e ≠ y → e ∈ A → e ∈ (A.erase x).erase y := fun e h1 h2 h3 =>
        mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, h3⟩⟩
      have hout : ∀ e, e ∈ (A.erase x).erase y → e ≠ x ∧ e ≠ y ∧ e ∈ A := fun e he =>
        ⟨(mem_erase.mp (mem_erase.mp he).2).1, (mem_erase.mp he).1, (mem_erase.mp (mem_erase.mp he).2).2⟩
      let ν : E → E := fun e => if e = x then y else if e = y then x else μ e
      have nx : ν x = y := by simp [ν]
      have ny : ν y = x := by simp [ν, hxy.symm]
      have no : ∀ e, e ≠ x → e ≠ y → ν e = μ e := fun e h1 h2 => by simp [ν, h1, h2]
      refine ⟨ν, ?_, ?_, ?_⟩
      · intro e he
        by_cases h1 : e = x
        · rw [h1, nx]; exact hy
        · by_cases h2 : e = y
          · rw [h2, ny]; exact hx
          · rw [no e h1 h2]; exact (hout _ (m1 e (hin e h1 h2 he))).2.2
      · intro e he
        by_cases h1 : e = x
        · rw [h1, nx, ny]
        · by_cases h2 : e = y
          · rw [h2, ny, nx]
          · have h3 := hout _ (m1 e (hin e h1 h2 he))
            rw [no e h1 h2, no _ h3.1 h3.2.1]; exact m2 e (hin e h1 h2 he)
      · intro c hc
        have h1 := m3 c (fun e he hne => by
          have h3 := hout e he
          have := hc e h3.2.2 (by rw [no e h3.1 h3.2.1]; exact hne)
          rwa [no e h3.1 h3.2.1] at this)
        have h2 := hc x hx (by rw [nx]; exact hxy.symm)
        rw [nx] at h2
        rw [← sum_erase_add A _ hx, ← sum_erase_add (A.erase x) _ hy', h2, hwxy]
        rw [← h1]
        congr 1
        cases c x <;> simp
    · push Not at h
      -- at most one end of each capacity
      have hcard : ∀ v, #(A.filter fun e => w e = v) ≤ 1 := by
        intro v
        rw [card_le_one]
        intro a ha b hb
        rw [mem_filter] at ha hb
        by_contra hab
        exact h a ha.1 b hb.1 hab (ha.2.trans hb.2.symm)
      obtain ⟨x, hx, hx1⟩ : ∃ x ∈ A, w x = 1 := by
        by_contra hno
        push Not at hno
        have : ∑ e ∈ A, w e = ∑ _e ∈ A, 2 :=
          sum_congr rfl fun e he => (hw e he).resolve_left (hno e he)
        rw [this, sum_const, smul_eq_mul] at hodd
        omega
      by_cases h2 : ∃ y ∈ A, w y = 2
      · obtain ⟨y, hy, hy2⟩ := h2
        have hxy : x ≠ y := fun e => by rw [e, hy2] at hx1; omega
        have hAe : A = {x, y} := by
          ext e
          rw [mem_insert, mem_singleton]
          constructor
          · intro he
            by_contra hno
            push Not at hno
            rcases hw e he with h3 | h3
            · exact h e he x hx hno.1 (h3.trans hx1.symm)
            · exact h e he y hy hno.2 (h3.trans hy2.symm)
          · rintro (rfl | rfl) <;> assumption
        refine ⟨fun e => if e = x then y else x, ?_, ?_, ?_⟩
        · intro e _; beta_reduce; split_ifs
          · exact hy
          · exact hx
        · intro e he
          rw [hAe, mem_insert, mem_singleton] at he
          rcases he with rfl | rfl
          · simp [hxy.symm]
          · simp [hxy.symm]
        · intro c hc
          have h3 := hc x hx (by simpa using hxy.symm)
          simp only [ite_true] at h3
          rw [hAe, sum_pair hxy, h3, hx1, hy2]
          cases c x <;> simp
      · push Not at h2
        have hAe : A = {x} := by
          ext e
          rw [mem_singleton]
          constructor
          · intro he
            by_contra hno
            exact h e he x hx hno (((hw e he).resolve_right (h2 e he)).trans hx1.symm)
          · rintro rfl; exact hx
        refine ⟨id, fun e he => he, fun e _ => rfl, fun c _ => ?_⟩
        rw [hAe, sum_singleton, hx1]
        cases c x <;> simp

/-- USA TST 2011 Problem 2. The roads form a finite set R. Road r connects the two different cities
`a r` and `b r` (several roads may connect the same two cities), and its capacity `cap r` is 1 or
2. At every city the sum of the capacities of its roads is odd. Then the roads can be directed
(`dir r = true` means from `a r` to `b r`, `dir r = false` means from `b r` to `a r`) such that at
every city the capacities of the entering roads and those of the leaving roads differ by exactly 1. -/
theorem tst2011_p2 {City R : Type*} [DecidableEq City] [Fintype R] (a b : R → City)
    (hab : ∀ r, a r ≠ b r) (cap : R → ℕ) (hcap : ∀ r, cap r = 1 ∨ cap r = 2)
    (hodd : ∀ v, Odd (∑ r with a r = v ∨ b r = v, cap r)) :
    ∃ dir : R → Bool, ∀ v : City,
      |((∑ r with (if dir r then b r else a r) = v, cap r : ℕ) : ℤ) -
        (∑ r with (if dir r then a r else b r) = v, cap r : ℕ)| = 1 := by
  classical
  let city : R × Bool → City := fun e => if e.2 then b e.1 else a e.1
  let w : R × Bool → ℕ := fun e => cap e.1
  have hends : ∀ (v : City) (f : R × Bool → ℤ), ∑ e with city e = v, f e =
      ∑ r, ((if b r = v then f (r, true) else 0) + if a r = v then f (r, false) else 0) := by
    intro v f
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    simp [city]
  have hloc : ∀ v : City, ∃ μ : R × Bool → R × Bool,
      (∀ e ∈ univ.filter (fun e => city e = v), μ e ∈ univ.filter (fun e => city e = v)) ∧
      (∀ e ∈ univ.filter (fun e => city e = v), μ (μ e) = e) ∧
      ∀ c : R × Bool → Bool, (∀ e ∈ univ.filter (fun e => city e = v), μ e ≠ e → c (μ e) = !c e) →
        |∑ e ∈ univ.filter (fun e => city e = v), (if c e then (w e : ℤ) else -(w e : ℤ))| = 1 := by
    intro v
    refine pairs w _ _ rfl (fun e _ => hcap e.1) ?_
    have h1 := Nat.odd_iff.mp (hodd v)
    have h2 : ((∑ e with city e = v, w e : ℕ) : ℤ) = (∑ r with a r = v ∨ b r = v, cap r : ℕ) := by
      push_cast
      rw [hends v (fun e => (w e : ℤ)), sum_filter]
      refine sum_congr rfl fun r _ => ?_
      have := hab r
      by_cases h3 : a r = v <;> by_cases h4 : b r = v
      · exact absurd (h3.trans h4.symm) this
      all_goals simp [h3, h4, w]
    rw [Nat.cast_injective h2]; exact h1
  choose μ m1 m2 m3 using hloc
  have mc : ∀ e, city (μ (city e) e) = city e := fun e =>
    (mem_filter.mp (m1 (city e) e (by simp))).2
  obtain ⟨c, c1, c2⟩ := direct (univ : Finset R) (fun e => μ (city e) e) (fun _ _ => mem_univ _)
    (fun e _ => by rw [mc e]; exact m2 (city e) e (by simp))
  refine ⟨fun r => c (r, true), fun v => ?_⟩
  have h := m3 v c (fun e he hne => by
    have hv := (mem_filter.mp he).2
    have := c2 e (mem_univ _) (by rw [hv]; exact hne)
    rwa [hv] at this)
  rw [hends] at h
  rw [← h]
  congr 1
  push_cast
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  have h3 := c1 r (mem_univ r)
  have h4 : c (r, false) = !c (r, true) := by rw [h3, Bool.not_not]
  rw [h4]
  have := hab r
  rcases Bool.eq_false_or_eq_true (c (r, true)) with hc | hc <;> by_cases h5 : a r = v <;> by_cases h6 : b r = v <;> simp [h5, h6, w, hc]

#print axioms tst2011_p2
