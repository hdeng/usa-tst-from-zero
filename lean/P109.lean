import Mathlib

open Finset

/-- `D(m, n) = f^{f(n)}(m) - f^{f(m)}(n)`. -/
def D (f : ℕ+ → ℕ+) (m n : ℕ+) : ℤ := ((f^[(f n : ℕ)] m : ℕ+) : ℤ) - ((f^[(f m : ℕ)] n : ℕ+) : ℤ)

section
variable (f : ℕ+ → ℕ+) (hD : ∀ m n, m ≠ n → D f m n ≠ 0) (C : ℕ) (hC : ∀ m n, |D f m n| ≤ C)

/-- The numbers reached from `c`. -/
def orb (c : ℕ+) : Set ℕ+ := {x | ∃ k : ℕ, f^[k] c = x}

include hD in
/-- Step 1. -/
lemma inj : Function.Injective f := by
  intro m n h
  by_contra hmn
  apply hD m n hmn
  obtain ⟨v, hv⟩ : ∃ v, (f n : ℕ) = v + 1 := ⟨(f n : ℕ) - 1, by have := (f n).pos; omega⟩
  rw [D, h, hv, Function.iterate_succ_apply, Function.iterate_succ_apply, h, sub_self]

lemma bdd_finite (B : ℕ) : {x : ℕ+ | (x : ℕ) ≤ B}.Finite := by
  apply Set.Finite.of_finite_image (f := fun x : ℕ+ => (x : ℕ))
  · apply (Set.finite_Iic B).subset
    rintro _ ⟨x, hx, rfl⟩; exact hx
  · intro x _ y _ h; exact PNat.coe_injective h

include hD hC in
/-- Step 2. -/
lemma no_loop (n : ℕ+) (k : ℕ) (hk : 0 < k) : f^[k] n ≠ n := by
  intro h
  have hfin : ∀ i, f^[i] n ∈ (range k).image fun i => f^[i] n := by
    intro i
    rw [mem_image]
    refine ⟨i % k, mem_range.2 (Nat.mod_lt _ hk), ?_⟩
    conv_rhs => rw [← Nat.mod_add_div i k, Function.iterate_add_apply, Function.iterate_mul,
      Function.iterate_fixed h]
  set B := ∑ x ∈ (range k).image fun i => f^[i] n, (x : ℕ) with hB
  have hle : ∀ i, (f^[i] n : ℕ) ≤ B := fun i =>
    single_le_sum (f := fun x : ℕ+ => (x : ℕ)) (fun _ _ => Nat.zero_le _) (hfin i)
  have hall : ∀ m, f^[(f n : ℕ)] m ∈ {x : ℕ+ | (x : ℕ) ≤ B + C} := by
    intro m
    have h1 := (abs_le.1 (hC m n)).2
    have h2 := hle (f m)
    rw [D] at h1
    show ((f^[(f n : ℕ)] m : ℕ+) : ℕ) ≤ B + C
    omega
  exact Set.infinite_of_injective_forall_mem ((inj f hD).iterate _) hall (bdd_finite _)

include hD hC in
lemma orb_inj (n : ℕ+) : Function.Injective fun k => f^[k] n := by
  have key : ∀ i j, i < j → f^[i] n ≠ f^[j] n := by
    intro i j hij h
    apply no_loop f hD C hC n (j - i) (by omega)
    apply (inj f hD).iterate i
    rw [← Function.iterate_add_apply, h]; congr 1; omega
  intro i j h
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (key i j h1)
  · exact h1
  · exact absurd h.symm (key j i h1)

include hD hC in
/-- Step 3: only finitely many numbers are not values of `f` (starts of chains). -/
lemma starts_finite : (Set.range f)ᶜ.Finite := by
  classical
  by_contra hinf
  obtain ⟨A, hA, hAc⟩ := Set.Infinite.exists_subset_card_eq hinf (2 * C + 2)
  set B := ∑ m ∈ A, (f m : ℕ) with hB
  have hle : ∀ m ∈ A, (f m : ℕ) ≤ B := fun m hm =>
    single_le_sum (f := fun x : ℕ+ => (f x : ℕ)) (fun _ _ => Nat.zero_le _) hm
  let ν : ℕ+ → ℕ+ := fun m => f^[B - f m] 1
  have hν : ∀ m ∈ A, f^[(f m : ℕ)] (ν m) = f^[B] 1 := by
    intro m hm
    show f^[(f m : ℕ)] (f^[B - f m] 1) = _
    rw [← Function.iterate_add_apply]; congr 1
    have := hle m hm; omega
  have hcard : A.card ≤ (Icc (((f^[B] 1 : ℕ+) : ℤ) - C) (((f^[B] 1 : ℕ+) : ℤ) + C)).card := by
    apply card_le_card_of_injOn (fun m => ((f^[(f (ν m) : ℕ)] m : ℕ+) : ℤ))
    · intro m hm
      have h1 := abs_le.1 (hC m (ν m))
      rw [D, hν m hm] at h1
      apply mem_coe.2
      rw [mem_Icc]
      constructor <;> linarith [h1.1, h1.2]
    · have key : ∀ m ∈ A, ∀ m' ∈ A, ∀ s t : ℕ, s ≤ t → f^[s] m = f^[t] m' → m = m' := by
        intro m hm m' _ s t hst h
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hst
        rw [Function.iterate_add_apply] at h
        have h2 := (inj f hD).iterate s h
        rcases u with _ | u
        · exact h2
        · rw [Function.iterate_succ_apply'] at h2
          exact absurd ⟨_, h2.symm⟩ (hA hm)
      intro m hm m' hm' h
      have h : f^[(f (ν m) : ℕ)] m = f^[(f (ν m') : ℕ)] m' := by
        apply PNat.coe_injective; simp only at h; exact_mod_cast h
      rcases le_total (f (ν m) : ℕ) (f (ν m') : ℕ) with h1 | h1
      · exact key m hm m' hm' _ _ h1 h
      · exact (key m' hm' m hm _ _ h1 h.symm).symm
  rw [hAc, Int.card_Icc] at hcard
  omega

include hD hC in
lemma compl_iter_finite (p : ℕ) : (Set.range f^[p])ᶜ.Finite := by
  induction p with
  | zero => simp
  | succ p ih =>
    apply (ih.union ((starts_finite f hD C hC).image f^[p])).subset
    intro x hx
    by_cases h : x ∈ Set.range f^[p]
    · right
      obtain ⟨y, rfl⟩ := h
      refine ⟨y, ?_, rfl⟩
      rintro ⟨z, rfl⟩
      exact hx ⟨z, by rw [Function.iterate_succ_apply]⟩
    · left; exact h

include hD hC in
/-- Step 4: the chain of `c` contains all but finitely many numbers. -/
lemma orb_cofinite (c : ℕ+) : (orb f c)ᶜ.Finite := by
  classical
  set R := (compl_iter_finite f hD C hC (f c)).toFinset with hR
  by_contra hinf
  obtain ⟨A, hA, hAc⟩ := Set.Infinite.exists_subset_card_eq hinf (R.card + C + 1)
  -- all members of `A` are at most `M`
  set M : ℕ := ∑ x ∈ A, (x : ℕ) with hM
  have hle : ∀ x ∈ A, (x : ℕ) ≤ M := fun x hx =>
    single_le_sum (f := fun x : ℕ+ => (x : ℕ)) (fun _ _ => Nat.zero_le _) hx
  let I : ℕ → Finset ℕ+ := fun M => (bdd_finite M).toFinset
  have hI : ∀ M x, x ∈ I M ↔ (x : ℕ) ≤ M := fun M x => by simp [I]
  have hIc : ∀ M, (I M).card = M := by
    intro M
    have : (I M).card = (Icc 1 M).card := by
      apply card_bij (fun (x : ℕ+) _ => (x : ℕ))
      · intro x hx; exact mem_Icc.2 ⟨x.pos, (hI _ _).1 hx⟩
      · intro x _ y _ h; exact PNat.coe_injective h
      · intro y hy
        have := mem_Icc.1 hy
        exact ⟨⟨y, by omega⟩, (hI _ _).2 this.2, rfl⟩
    rw [this, Nat.card_Icc]; omega
  have hpre : ∀ x ∈ I M \ R, ∃ n, f^[(f c : ℕ)] n = x := by
    intro x hx
    have := (mem_sdiff.1 hx).2
    rw [hR, Set.Finite.mem_toFinset, Set.mem_compl_iff, not_not] at this
    exact this
  choose! ν hν using hpre
  have h1 : (I M \ R).card ≤ ((I (M + C)) \ A).card := by
    apply card_le_card_of_injOn (fun x => f^[(f (ν x) : ℕ)] c)
    · intro x hx
      have hx := mem_coe.1 hx
      have h2 := abs_le.1 (hC (ν x) c)
      rw [D, hν x hx] at h2
      have h3 := (hI _ _).1 (mem_sdiff.1 hx).1
      apply mem_coe.2
      rw [mem_sdiff, hI]
      constructor
      · have := h2.1
        push_cast at this ⊢; omega
      · intro h4; exact hA h4 ⟨_, rfl⟩
    · intro x hx y hy h
      have h2 := orb_inj f hD C hC c h
      have h3 := inj f hD (PNat.coe_injective h2)
      rw [← hν x (mem_coe.1 hx), ← hν y (mem_coe.1 hy), h3]
  have h2 : A ⊆ I (M + C) := fun x hx => (hI _ _).2 ((hle x hx).trans (Nat.le_add_right _ _))
  have h3 := card_sdiff_add_card_eq_card h2
  have h4 := le_card_sdiff R (I M)
  rw [hIc] at h3 h4
  omega

include hD hC in
/-- Step 5: there is only one chain, and it has a start. -/
lemma one_chain : ∃ s, ∀ x, x ∈ orb f s := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, ∀ t, (orb f s)ᶜ.ncard ≤ (orb f t)ᶜ.ncard := by
    have h : ∃ k, ∃ s, (orb f s)ᶜ.ncard = k := ⟨_, 1, rfl⟩
    obtain ⟨s, hs⟩ := Nat.find_spec h
    exact ⟨s, fun t => hs ▸ Nat.find_min' h ⟨t, rfl⟩⟩
  refine ⟨s, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨y, hy⟩ := hno
  -- some iterate of `y` is on the chain of `s`
  have h1 : ∃ j, f^[j] y ∈ orb f s := by
    by_contra hj
    push Not at hj
    exact Set.infinite_of_injective_forall_mem (orb_inj f hD C hC y) hj (orb_cofinite f hD C hC s)
  obtain ⟨j, i, hij⟩ := h1
  have h2 : ∃ k, f^[k] y = s := by
    rcases le_total j i with h | h
    · exfalso; apply hy
      refine ⟨i - j, ?_⟩
      apply (inj f hD).iterate j
      rw [← Function.iterate_add_apply, ← hij]; congr 1; omega
    · refine ⟨j - i, ?_⟩
      apply (inj f hD).iterate i
      rw [← Function.iterate_add_apply, hij]; congr 1; omega
  obtain ⟨k, hk⟩ := h2
  have h3 : (orb f y)ᶜ ⊂ (orb f s)ᶜ := by
    apply compl_lt_compl_iff_lt.2
    refine ⟨?_, fun h => hy (h ⟨0, rfl⟩)⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨i + k, by rw [Function.iterate_add_apply, hk]⟩
  exact absurd (hs y) (not_le.2 (Set.ncard_lt_ncard h3 (orb_cofinite f hD C hC s)))

include hD hC in
/-- Steps 6 to 10. -/
lemma contra : False := by
  classical
  obtain ⟨s, hs⟩ := one_chain f hD C hC
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ+, ∀ k, g k = f^[k] s := ⟨_, fun _ => rfl⟩
  have ginj : Function.Injective g := by
    intro i j h; rw [hg, hg] at h; exact orb_inj f hD C hC s h
  have gsurj : ∀ x, ∃ k, g k = x := by
    intro x; obtain ⟨k, hk⟩ := hs x; exact ⟨k, by rw [hg, hk]⟩
  have hfg : ∀ k, f (g k) = g (k + 1) := by
    intro k; rw [hg, hg, Function.iterate_succ_apply']
  have hit : ∀ r k, f^[r] (g k) = g (r + k) := by
    intro r k; rw [hg, hg, Function.iterate_add_apply]
  have hDg : ∀ a b, D f (g a) (g b) = (g (g (b + 1) + a) : ℤ) - (g (g (a + 1) + b) : ℤ) := by
    intro a b; rw [D, hfg, hfg, hit, hit]
  -- step 6
  have hdiff : ∀ x y, 1 ≤ x → 1 ≤ y → (g x : ℤ) - x = (g y : ℤ) - y → x = y := by
    intro x y hx hy h
    by_contra hne
    apply hD (g (x - 1)) (g (y - 1)) (fun h' => hne (by have := ginj h'; omega))
    rw [hDg, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy]
    have : (g y : ℕ) + (x - 1) = (g x : ℕ) + (y - 1) := by omega
    rw [this, sub_self]
  -- step 7
  have h7 : ∀ M : ℕ, ∃ B, 1 ≤ B ∧ (g B : ℤ) ≤ B - M := by
    intro M
    by_contra hno
    push Not at hno
    have hfin : {x : ℕ | 1 ≤ x ∧ (g x : ℤ) - x ≤ 1}.Finite := by
      apply Set.Finite.of_finite_image (f := fun x : ℕ => (g x : ℤ) - x)
      · apply (Set.finite_Icc (-(M : ℤ)) 1).subset
        rintro _ ⟨x, hx, rfl⟩
        have := hno x hx.1
        exact ⟨by simp only; linarith, hx.2⟩
      · intro x hx y hy h; exact hdiff x y hx.1 hy.1 h
    obtain ⟨B0, hB0⟩ := hfin.bddAbove
    have hbig : ∀ x, B0 < x → x + 2 ≤ (g x : ℕ) := by
      intro x hx
      by_contra h
      have : x ∈ {x : ℕ | 1 ≤ x ∧ (g x : ℤ) - x ≤ 1} := ⟨by omega, by omega⟩
      exact absurd (hB0 this) (not_le.2 hx)
    have hsub : Icc 1 (B0 + 2) ⊆ (range (B0 + 1)).image fun k => (g k : ℕ) := by
      intro v hv
      have hv := mem_Icc.1 hv
      obtain ⟨k, hk⟩ := gsurj ⟨v, by omega⟩
      have hk' : (g k : ℕ) = v := by rw [hk]
      refine mem_image.2 ⟨k, mem_range.2 ?_, hk'⟩
      by_contra h
      have := hbig k (by omega)
      omega
    have h1 := (card_le_card hsub).trans card_image_le
    rw [Nat.card_Icc, card_range] at h1
    omega
  -- step 8
  obtain ⟨e, he⟩ := gsurj 1
  obtain ⟨B, hB1, hB⟩ := h7 (C + e)
  have hTfin : {t : ℕ | |(g t : ℤ) - g B| ≤ C}.Finite := by
    apply Set.Finite.of_finite_image (f := g) _ ginj.injOn
    apply (bdd_finite ((g B : ℕ) + C)).subset
    rintro _ ⟨t, ht, rfl⟩
    have ht : |(g t : ℤ) - g B| ≤ C := ht
    have := (abs_le.1 ht).2
    show (g t : ℕ) ≤ _
    omega
  obtain ⟨t, ht, htmax⟩ := hTfin.exists_maximal ⟨B, by simp⟩
  have hmax : ∀ x, |(g x : ℤ) - g B| ≤ C → x ≤ t := by
    intro x hx
    rcases le_total x t with h | h
    · exact h
    · exact htmax hx h
  have htB : B ≤ t := hmax B (by simp)
  have ht' : |(g t : ℤ) - g B| ≤ C := ht
  have ht1 := abs_le.1 ht'
  push_cast at hB
  -- step 9
  obtain ⟨b, hb⟩ : ∃ b, (g t : ℕ) + b = B := ⟨B - g t, by omega⟩
  have h9 := hC (g (t - 1)) (g b)
  rw [hDg, Nat.sub_add_cancel (hB1.trans htB), hb] at h9
  have h10 := hmax _ h9
  have h11 : (g (b + 1) : ℕ) = 1 := by have := (g (b + 1)).pos; omega
  have h12 : b + 1 = e := by
    apply ginj; rw [he]; apply PNat.coe_injective; rw [h11]; rfl
  -- step 10
  omega
end

/-- USA TST 2023 Problem 6. Let `f` be a function from the positive integers to themselves and
`D(m, n) = f^{f(n)}(m) - f^{f(m)}(n)`. If `D(m, n) ≠ 0` for all distinct `m, n`, then `D` is
unbounded: for every constant `C` there are `m, n` with `|D(m, n)| > C`. -/
theorem tst2023_p6 (f : ℕ+ → ℕ+) (hD : ∀ m n, m ≠ n → D f m n ≠ 0) :
    ∀ C : ℝ, ∃ m n, C < |(D f m n : ℝ)| := by
  intro C
  by_contra hno
  push Not at hno
  apply contra f hD ⌈C⌉₊
  intro m n
  have h1 := (hno m n).trans (Nat.le_ceil C)
  exact_mod_cast h1

#print axioms tst2023_p6
