import Mathlib

/-- A function on pairs of nonnegative integers is great if every unit square gives `1`. -/
def Great (f : ℕ → ℕ → ℤ) : Prop :=
  ∀ m n : ℕ, f (m + 1) (n + 1) * f m n - f (m + 1) n * f m (n + 1) = 1

/-- `A ~ B`: some great function has first column `A` and top row `B`. -/
def Sim (A B : ℕ → ℤ) : Prop :=
  ∃ f : ℕ → ℕ → ℤ, Great f ∧ (∀ n, f n 0 = A n) ∧ ∀ n, f 0 n = B n

/-- The sequence with first terms `x, y` and `u (n+2) = r n * u (n+1) - u n`. -/
def rec2 (r : ℕ → ℤ) (x y : ℤ) : ℕ → ℤ
  | 0 => x
  | 1 => y
  | n + 2 => r n * rec2 r x y (n + 1) - rec2 r x y n

/-- The three conditions of the claim. -/
def Cond (A B : ℕ → ℤ) : Prop :=
  A 0 = B 0 ∧ A 0 ∣ A 1 * B 1 + 1 ∧ (∀ n, A (n + 1) ∣ A n + A (n + 2)) ∧
    ∀ n, B (n + 1) ∣ B n + B (n + 2)

lemma cond_of_sim (A B : ℕ → ℤ) (h : Sim A B) : Cond A B := by
  obtain ⟨f, hf, hA, hB⟩ := h
  refine ⟨by rw [← hA, ← hB], ⟨f 1 1, ?_⟩, fun n => ?_, fun n => ?_⟩
  · have := hf 0 0
    rw [← hA, ← hA, ← hB]
    simp only [zero_add] at this
    linear_combination -this
  · have h1 := hf n 0
    have h2 := hf (n + 1) 0
    simp only [zero_add, hA] at h1 h2
    have hcop : IsCoprime (A (n + 1)) (f (n + 1) 1) := ⟨-f n 1, A n, by linear_combination h1⟩
    apply hcop.dvd_of_dvd_mul_left
    exact ⟨f n 1 + f (n + 2) 1, by linear_combination h1 - h2⟩
  · have h1 := hf 0 n
    have h2 := hf 0 (n + 1)
    simp only [zero_add, hB] at h1 h2
    have hcop : IsCoprime (B (n + 1)) (f 1 (n + 1)) := ⟨-f 1 n, B n, by linear_combination h1⟩
    apply hcop.dvd_of_dvd_mul_left
    exact ⟨f 1 n + f 1 (n + 2), by linear_combination h1 - h2⟩

lemma sim_of_cond (A B : ℕ → ℤ) (h : Cond A B) : Sim A B := by
  obtain ⟨h0, ⟨t, ht⟩, hA, hB⟩ := h
  choose r hr using hA
  choose s hs using hB
  let row1 : ℕ → ℤ := rec2 s (A 1) t
  have hsq0 : ∀ n, row1 (n + 1) * B n - row1 n * B (n + 1) = 1 := by
    intro n
    induction n with
    | zero => change t * B 0 - A 1 * B 1 = 1; rw [← h0]; linear_combination -ht
    | succ n ih =>
      have e1 : row1 (n + 2) = s n * row1 (n + 1) - row1 n := rfl
      have e2 := hs n
      change row1 (n + 2) * B (n + 1) - row1 (n + 1) * B (n + 2) = 1
      rw [e1]; linear_combination ih - row1 (n + 1) * e2
  refine ⟨fun m n => rec2 r (B n) (row1 n) m, ?_, ?_, fun n => rfl⟩
  · intro m n
    induction m with
    | zero => exact hsq0 n
    | succ m ih =>
      have e : ∀ k, rec2 r (B k) (row1 k) (m + 2)
          = r m * rec2 r (B k) (row1 k) (m + 1) - rec2 r (B k) (row1 k) m := fun k => rfl
      simp only at ih ⊢
      change rec2 r (B (n + 1)) (row1 (n + 1)) (m + 2) * _ - rec2 r (B n) (row1 n) (m + 2) * _ = 1
      rw [e, e]; linear_combination ih
  · intro n
    have both : ∀ n, rec2 r (B 0) (row1 0) n = A n ∧ rec2 r (B 0) (row1 0) (n + 1) = A (n + 1) := by
      intro n
      induction n with
      | zero => exact ⟨h0.symm, rfl⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        change r n * rec2 r (B 0) (row1 0) (n + 1) - rec2 r (B 0) (row1 0) n = A (n + 2)
        rw [ih.1, ih.2]; linear_combination -(hr n)
    exact (both n).1

/-- USA TST 2019 Problem 4. A function `f` from pairs of nonnegative integers to the integers is
great if `f(m+1,n+1) f(m,n) - f(m+1,n) f(m,n+1) = 1` for all `m, n`. For integer sequences write
`A ~ B` if some great `f` has `f(n,0) = a n` and `f(0,n) = b n` for all `n`.
If `A ~ B`, `B ~ C` and `C ~ D`, then `D ~ A`. -/
theorem tst2019_p4 (A B C D : ℕ → ℤ) (hAB : Sim A B) (hBC : Sim B C) (hCD : Sim C D) :
    Sim D A := by
  obtain ⟨a0, ⟨α, a1⟩, a2, -⟩ := cond_of_sim A B hAB
  obtain ⟨b0, ⟨β, b1⟩, -, -⟩ := cond_of_sim B C hBC
  obtain ⟨c0, ⟨γ, c1⟩, -, d2⟩ := cond_of_sim C D hCD
  apply sim_of_cond
  refine ⟨by rw [← c0, ← b0, ← a0], ⟨β * D 1 * A 1 + α + γ - D 0 * α * γ, ?_⟩, d2, a2⟩
  have k1 : A 0 = D 0 := by rw [a0, b0, c0]
  have k2 : B 0 = D 0 := by rw [b0, c0]
  rw [k1] at a1
  rw [k2] at b1
  rw [c0] at c1
  have a1' : A 1 * B 1 = D 0 * α - 1 := by linarith
  have b1' : B 1 * C 1 = D 0 * β - 1 := by linarith
  have c1' : C 1 * D 1 = D 0 * γ - 1 := by linarith
  linear_combination (D 1 * A 1) * b1' - (C 1 * D 1) * a1' - (D 0 * α - 1) * c1'

#print axioms tst2019_p4
