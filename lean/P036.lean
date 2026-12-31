import Mathlib

open Finset fwdDiff

/-- `z` is a `p`-pod. -/
def IsPod (p : ℕ) (z : ℕ → ℤ) : Prop :=
  ∀ e : ℕ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    (p : ℤ) ^ e ∣ ∑ k ∈ range (m + 1), (-1) ^ k * (m.choose k : ℤ) * z k

/-- The left entry of row `m` of the difference table is the sum of the problem up to a sign. -/
lemma left_entry (z : ℕ → ℤ) (m : ℕ) :
    Δ_[1] ^[m] z 0 = (-1) ^ m * ∑ k ∈ range (m + 1), (-1) ^ k * (m.choose k : ℤ) * z k := by
  rw [fwdDiff_iter_eq_sum_shift, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkm : k ≤ m := by have := mem_range.1 hk; omega
  have e : ((-1 : ℤ)) ^ (m - k) = (-1) ^ m * (-1) ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
    rw [Nat.add_sub_cancel_left, pow_add]
    have : ((-1 : ℤ)) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(-1 : ℤ) ^ j) * this
  rw [e]; simp; ring

lemma row_succ (z : ℕ → ℤ) (m n : ℕ) : Δ_[1] ^[m + 1] z n = Δ_[1] ^[m] z (n + 1) - Δ_[1] ^[m] z n := by
  rw [Function.iterate_succ_apply']; rfl

/-- Row `N` of the table vanishes modulo `M`. -/
def Dies (M : ℤ) (N : ℕ) (z : ℕ → ℤ) : Prop := ∀ n, M ∣ Δ_[1] ^[N] z n

lemma Dies.later {M : ℤ} {N : ℕ} {z : ℕ → ℤ} (h : Dies M N z) : ∀ j, Dies M (N + j) z := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    intro n
    rw [← add_assoc, row_succ]
    exact dvd_sub (ih _) (ih _)

lemma pod_iff (p : ℕ) (z : ℕ → ℤ) : IsPod p z ↔ ∀ e : ℕ, ∃ N, Dies ((p : ℤ) ^ e) N z := by
  have hsum : ∀ (e m : ℕ), (p : ℤ) ^ e ∣ ∑ k ∈ range (m + 1), (-1) ^ k * (m.choose k : ℤ) * z k ↔
      (p : ℤ) ^ e ∣ Δ_[1] ^[m] z 0 := by
    intro e m
    rw [left_entry]
    have hu : IsUnit ((-1 : ℤ) ^ m) := (isUnit_one.neg).pow m
    exact (hu.dvd_mul_left).symm
  constructor
  · intro h e
    obtain ⟨N, hN⟩ := h e
    refine ⟨N, fun n => ?_⟩
    have key : ∀ n m, N ≤ m → (p : ℤ) ^ e ∣ Δ_[1] ^[m] z n := by
      intro n
      induction n with
      | zero => intro m hm; exact (hsum e m).1 (hN m hm)
      | succ n ih =>
        intro m hm
        have h1 := row_succ z m n
        have h2 : Δ_[1] ^[m] z (n + 1) = Δ_[1] ^[m + 1] z n + Δ_[1] ^[m] z n := by rw [h1]; ring
        rw [h2]
        exact dvd_add (ih (m + 1) (by omega)) (ih m hm)
    exact key n N le_rfl
  · intro h e
    obtain ⟨N, hN⟩ := h e
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact (hsum e _).2 (hN.later j 0)

lemma row_shift (z : ℕ → ℤ) (m : ℕ) : ∀ n,
    Δ_[1] ^[m] (fun k => z (k + 1)) n = Δ_[1] ^[m] z (n + 1) := by
  induction m with
  | zero => intro n; rfl
  | succ m ih => intro n; rw [row_succ, row_succ, ih, ih]

lemma dies_mul (M : ℤ) : ∀ (S A B : ℕ) (x y : ℕ → ℤ), A + B = S → Dies M A x → Dies M B y →
    Dies M S (fun n => x n * y n) := by
  intro S
  induction S with
  | zero =>
    intro A B x y h hx _ n
    obtain rfl : A = 0 := by omega
    exact Dvd.dvd.mul_right (hx n) _
  | succ S ih =>
    intro A B x y h hx hy
    rcases A with _ | A
    · have h0 : Dies M 0 (fun n => x n * y n) := fun n => Dvd.dvd.mul_right (hx n) _
      have := h0.later (S + 1)
      rwa [zero_add] at this
    · rcases B with _ | B
      · have h0 : Dies M 0 (fun n => x n * y n) := fun n => Dvd.dvd.mul_left (hy n) _
        have := h0.later (S + 1)
        rwa [zero_add] at this
      · -- the product rule for differences
        have hprod : Δ_[1] (fun n => x n * y n)
            = (fun n => x (n + 1) * Δ_[1] y n) + (fun n => Δ_[1] x n * y n) := by
          funext n
          simp only [fwdDiff, Pi.add_apply]; ring
        have h1 : Dies M S (fun n => x (n + 1) * Δ_[1] y n) := by
          apply ih (A + 1) B (fun n => x (n + 1)) (Δ_[1] y) (by omega)
          · intro n; rw [row_shift]; exact hx _
          · intro n; have := hy n; rwa [Function.iterate_succ_apply] at this
        have h2 : Dies M S (fun n => Δ_[1] x n * y n) := by
          apply ih A (B + 1) (Δ_[1] x) y (by omega) _ hy
          intro n; have := hx n; rwa [Function.iterate_succ_apply] at this
        intro n
        rw [Function.iterate_succ_apply, hprod, fwdDiff_iter_add]
        exact dvd_add (h1 n) (h2 n)

/-- USA TST 2011 Problem 3. Let `p` be a prime. An integer sequence `z` is a `p`-pod if for each
`e ≥ 0` there is `N ≥ 0` such that for all `m ≥ N` the number `p ^ e` divides
`∑_{k=0}^{m} (-1)^k C(m,k) z_k`. If `x` and `y` are `p`-pods, then so is `n ↦ x n * y n`. -/
theorem tst2011_p3 (p : ℕ) (_hp : p.Prime) (x y : ℕ → ℤ) (hx : IsPod p x) (hy : IsPod p y) :
    IsPod p (fun n => x n * y n) := by
  rw [pod_iff] at *
  intro e
  obtain ⟨A, hA⟩ := hx e
  obtain ⟨B, hB⟩ := hy e
  exact ⟨A + B, dies_mul _ _ A B x y rfl hA hB⟩

#print axioms tst2011_p3
