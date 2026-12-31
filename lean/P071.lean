import Mathlib

/-- The orbit {x, f x, f (f x), …} of x. -/
def orb {n : ℕ} (f : Equiv.Perm (Fin n)) (x : Fin n) : Set (Fin n) := {y | ∃ m : ℕ, f^[m] x = y}

/-- The number of different orbits. -/
noncomputable def c {n : ℕ} (f : Equiv.Perm (Fin n)) : ℕ := (Set.range (orb f)).ncard

/-- The functions that take equal values at x and f x. -/
def inv {n : ℕ} (f : Equiv.Perm (Fin n)) : Submodule ℚ (Fin n → ℚ) where
  carrier := {g | ∀ x, g (f x) = g x}
  add_mem' := fun ha hb x => by simp only [Pi.add_apply, ha x, hb x]
  zero_mem' := fun x => rfl
  smul_mem' := fun r a ha x => by simp only [Pi.smul_apply, ha x]

lemma orb_self {n : ℕ} (f : Equiv.Perm (Fin n)) (x : Fin n) : x ∈ orb f x := ⟨0, rfl⟩

lemma orb_next {n : ℕ} (f : Equiv.Perm (Fin n)) (x : Fin n) : orb f (f x) = orb f x := by
  ext y
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
  · rintro ⟨m, rfl⟩
    rcases m with _ | m
    · -- x itself is reached from f x, because f has finite order
      refine ⟨orderOf f - 1, ?_⟩
      have h1 := orderOf_pos f
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel h1,
        Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
      rfl
    · exact ⟨m, by rw [Function.iterate_succ_apply]⟩

/-- An invariant function is the same as a function on the orbits. -/
lemma finrank_inv {n : ℕ} (f : Equiv.Perm (Fin n)) : Module.finrank ℚ (inv f) = c f := by
  classical
  have hconst : ∀ g ∈ inv f, ∀ x y, orb f x = orb f y → g x = g y := by
    intro g hg x y h
    have hit : ∀ m x, g (f^[m] x) = g x := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih => intro x; rw [Function.iterate_succ_apply, ih]; exact hg x
    have : y ∈ orb f x := h ▸ orb_self f y
    obtain ⟨m, rfl⟩ := this
    exact (hit m x).symm
  let e : inv f ≃ₗ[ℚ] (Set.range (orb f) → ℚ) :=
    { toFun := fun g O => g.1 O.2.choose
      map_add' := fun a b => rfl
      map_smul' := fun r a => rfl
      invFun := fun h => ⟨fun x => h ⟨orb f x, x, rfl⟩, fun x => by
        beta_reduce
        congr 1; exact Subtype.ext (orb_next f x)⟩
      left_inv := fun g => by
        apply Subtype.ext
        funext x
        exact hconst g.1 g.2 _ _ (Set.mem_range_self (f := orb f) x).choose_spec
      right_inv := fun h => by
        funext O
        change h ⟨orb f O.2.choose, _⟩ = h O
        congr 1; exact Subtype.ext O.2.choose_spec }
  have : Fintype (Set.range (orb f)) := Fintype.ofFinite _
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, c, Set.ncard_eq_toFinset_card',
    Set.toFinset_card]

/-- Two bijections. -/
lemma two {n : ℕ} (f g : Equiv.Perm (Fin n)) : c f + c g ≤ n + c (f * g) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (inv f) (inv g)
  have h2 : Module.finrank ℚ ↥(inv f ⊔ inv g) ≤ n := by
    have := Submodule.finrank_le (inv f ⊔ inv g)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  have h3 : inv f ⊓ inv g ≤ inv (f * g) := by
    rintro a ⟨ha, hb⟩ x
    rw [Equiv.Perm.mul_apply, ha, hb]
  have h4 := Submodule.finrank_mono h3
  rw [finrank_inv] at h4
  rw [finrank_inv, finrank_inv] at h1
  omega

lemma c_one (n : ℕ) : c (1 : Equiv.Perm (Fin n)) = n := by
  have : ∀ x : Fin n, orb 1 x = {x} := by
    intro x
    ext y
    constructor
    · rintro ⟨m, rfl⟩
      rw [Equiv.Perm.iterate_eq_pow, one_pow]; rfl
    · rintro rfl; exact orb_self _ _
  unfold c
  rw [← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  intro x y h
  rw [this, this] at h
  exact Set.singleton_injective h

/-- USA TST 2016 Problem 1. S is the set `Fin n` with n elements. The orbit of x under a bijection f
is {x, f x, f (f x), …}, and `c f` is the number of different orbits. For k ≥ 1 bijections
f 0, …, f (k-1) of S (the product of permutations is their composition, so the product of the list is
f 0 ∘ f 1 ∘ … ∘ f (k-1)): c (f 0) + … + c (f (k-1)) ≤ n (k - 1) + c (f 0 ∘ … ∘ f (k-1)). -/
theorem tst2016_p1 (n k : ℕ) (hk : 1 ≤ k) (f : Fin k → Equiv.Perm (Fin n)) :
    ∑ i, c (f i) ≤ n * (k - 1) + c (List.ofFn f).prod := by
  have key : ∀ l : List (Equiv.Perm (Fin n)), (l.map c).sum + n ≤ n * l.length + c l.prod := by
    intro l
    induction l with
    | nil => simp [c_one]
    | cons g l ih =>
      have := two g l.prod
      rw [List.map_cons, List.sum_cons, List.length_cons, List.prod_cons, Nat.mul_succ]
      omega
  have h := key (List.ofFn f)
  rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.mul_succ] at h
  simp only [Function.comp] at h
  rw [Nat.add_sub_cancel]
  omega

#print axioms tst2016_p1
