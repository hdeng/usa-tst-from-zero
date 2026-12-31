import Mathlib

/-- One use of the diode from usamon `d.1` to usamon `d.2`. The state `s` says which usamons have
an electron. The electron jumps exactly when `d.1` has one and `d.2` has none. -/
def diode {n : ℕ} (s : Fin n → Bool) (d : Fin n × Fin n) : Fin n → Bool :=
  if s d.1 = true ∧ s d.2 = false then Function.update (Function.update s d.1 false) d.2 true else s

/-- For every list of uses there is an order of the usamons (`σ x` is the place of `x`) such that,
if at the start exactly the first k places of the original order are charged, then at the end
exactly the first k places of the new order are charged. -/
lemma staircase {n : ℕ} (steps : List (Fin n × Fin n)) (h : ∀ d ∈ steps, d.1 ≠ d.2) :
    ∃ σ : Equiv.Perm (Fin n), ∀ (k : ℕ) (x : Fin n),
      steps.foldl diode (fun y => decide ((y : ℕ) < k)) x = decide ((σ x : ℕ) < k) := by
  induction steps using List.reverseRecOn with
  | nil => exact ⟨1, fun k x => rfl⟩
  | append_singleton l d ih =>
    obtain ⟨σ, hσ⟩ := ih fun e he => h e (by simp [he])
    have hd : d.1 ≠ d.2 := h d (by simp)
    obtain ⟨a, b⟩ := d
    simp only at hd
    have hf : ∀ k : ℕ, l.foldl diode (fun y => decide ((y : ℕ) < k))
        = fun x => decide ((σ x : ℕ) < k) := fun k => funext (hσ k)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hf]
    by_cases hab : (σ a : ℕ) < σ b
    · refine ⟨(Equiv.swap a b).trans σ, fun k x => ?_⟩
      unfold diode
      change _ = decide ((σ (Equiv.swap a b x) : ℕ) < k)
      by_cases hxa : x = a
      · subst hxa
        rw [Equiv.swap_apply_left]
        split_ifs with hc
        · rw [Function.update_of_ne hd, Function.update_self]; exact hc.2.symm
        · simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
          simp only [decide_eq_decide]; omega
      · by_cases hxb : x = b
        · subst hxb
          rw [Equiv.swap_apply_right]
          split_ifs with hc
          · rw [Function.update_self]; exact hc.1.symm
          · simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
            simp only [decide_eq_decide]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
          split_ifs
          · rw [Function.update_of_ne hxb, Function.update_of_ne hxa]
          · rfl
    · refine ⟨σ, fun k x => ?_⟩
      unfold diode
      rw [ite_eq_right]
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      omega

/-- USA TST 2015 Problem 3. The answer is no. The physicist never learns anything, so her plan is
a fixed finite list of diode uses, each from one usamon to a different one. There is no such list
after which two different usamons i, j have equal states whatever the starting state was. -/
theorem tst2015_p3 :
    ¬ ∃ (steps : List (Fin 2015 × Fin 2015)) (i j : Fin 2015),
      (∀ d ∈ steps, d.1 ≠ d.2) ∧ i ≠ j ∧
      ∀ s : Fin 2015 → Bool, steps.foldl diode s i = steps.foldl diode s j := by
  rintro ⟨steps, i, j, h, hij, heq⟩
  obtain ⟨σ, hσ⟩ := staircase steps h
  have key : ∀ k : ℕ, ((σ i : ℕ) < k ↔ (σ j : ℕ) < k) := by
    intro k
    have := heq fun y => decide ((y : ℕ) < k)
    rw [hσ, hσ] at this
    simpa using this
  have h1 := key (σ i + 1)
  have h2 := key (σ j + 1)
  have : (σ i : ℕ) = σ j := by omega
  exact hij (σ.injective (Fin.ext this))

#print axioms tst2015_p3
