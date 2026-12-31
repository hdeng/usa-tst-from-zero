import Mathlib

open Polynomial

variable (p : ℕ)

/-- `Ψ(∑ aᵢ xⁱ) = ∑ aᵢ x^(pⁱ)`. -/
noncomputable def Psi (F : (ZMod p)[X]) : (ZMod p)[X] := F.sum (fun i a => C a * X ^ p ^ i)

/-- The greatest common divisor, normalized to have leading coefficient `1`. -/
noncomputable def mgcd [Fact p.Prime] (F G : (ZMod p)[X]) : (ZMod p)[X] :=
  normalize (EuclideanDomain.gcd F G)

lemma psi_add (F G : (ZMod p)[X]) : Psi p (F + G) = Psi p F + Psi p G := by
  apply sum_add_index
  · intro i; simp
  · intro i a b; rw [C_add, add_mul]

lemma psi_monomial (n : ℕ) (a : ZMod p) : Psi p (monomial n a) = C a * X ^ p ^ n :=
  sum_monomial_index _ _ (by simp)

/-- Step 3: `Ψ(xʲ F) = Ψ(F)^(pʲ)`, here with a constant factor. -/
lemma psi_mul_monomial [Fact p.Prime] (F : (ZMod p)[X]) (j : ℕ) (r : ZMod p) :
    Psi p (F * monomial j r) = C r * Psi p F ^ p ^ j := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => rw [add_mul, psi_add, hF, hG, psi_add, add_pow_char_pow]; ring
  | monomial n a =>
    rw [monomial_mul_monomial, psi_monomial, psi_monomial, mul_pow, ← C_pow, ZMod.pow_card_pow,
      ← pow_mul, ← pow_add, C_mul]
    ring

/-- Step 4. -/
lemma psi_dvd [Fact p.Prime] {D N : (ZMod p)[X]} (h : D ∣ N) : Psi p D ∣ Psi p N := by
  obtain ⟨r, rfl⟩ := h
  induction r using Polynomial.induction_on' with
  | add F G hF hG => rw [mul_add, psi_add]; exact dvd_add hF hG
  | monomial n a =>
    rw [psi_mul_monomial]
    exact Dvd.dvd.mul_left (dvd_pow_self _ (pow_pos (Fact.out : p.Prime).pos _).ne') _

lemma psi_coeff [Fact p.Prime] (F : (ZMod p)[X]) (n : ℕ) : (Psi p F).coeff (p ^ n) = F.coeff n := by
  have hinj : ∀ m, p ^ n = p ^ m ↔ n = m := fun m =>
    ⟨fun h => Nat.pow_right_injective (Fact.out : p.Prime).two_le h, fun h => by rw [h]⟩
  induction F using Polynomial.induction_on' with
  | add F G hF hG => rw [psi_add, coeff_add, hF, hG, coeff_add]
  | monomial m a =>
    rw [psi_monomial, coeff_C_mul, coeff_X_pow]
    by_cases h : n = m
    · subst h; simp
    · rw [ite_eq_right (fun h' => h ((hinj m).1 h')), mul_zero]
      exact (coeff_monomial_of_ne _ (by first | exact h | exact Ne.symm h)).symm

lemma psi_monic [Fact p.Prime] {F : (ZMod p)[X]} (h : F.Monic) : (Psi p F).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one (p ^ F.natDegree)
  · rw [Psi]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    refine le_trans (natDegree_C_mul_X_pow_le _ _) ?_
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (le_natDegree_of_mem_supp i hi)
  · rw [psi_coeff]; exact h

/-- USA TST 2016 Problem 3. Let `p` be a prime and
`Ψ : F_p[x] → F_p[x]`, `Ψ(∑ aᵢ xⁱ) = ∑ aᵢ x^(pⁱ)`. For nonzero `F, G` in `F_p[x]`,
`Ψ(gcd(F, G)) = gcd(Ψ(F), Ψ(G))`, where gcd is the monic greatest common divisor. -/
theorem tst2016_p3 [Fact p.Prime] (F G : (ZMod p)[X]) (hF : F ≠ 0) (_hG : G ≠ 0) :
    Psi p (mgcd p F G) = mgcd p (Psi p F) (Psi p G) := by
  have hF' : Psi p F ≠ 0 := by
    intro h
    apply hF
    ext n
    rw [← psi_coeff, h]; simp
  have hne : ∀ A B : (ZMod p)[X], A ≠ 0 → EuclideanDomain.gcd A B ≠ 0 := by
    intro A B hA h
    exact hA (EuclideanDomain.gcd_eq_zero_iff.1 h).1
  have hmon : ∀ A B : (ZMod p)[X], A ≠ 0 → (mgcd p A B).Monic := fun A B hA =>
    monic_normalize (hne A B hA)
  have hass : ∀ A B : (ZMod p)[X], Associated (mgcd p A B) (EuclideanDomain.gcd A B) :=
    fun A B => normalize_associated _
  apply eq_of_monic_of_associated (psi_monic p (hmon F G hF)) (hmon _ _ hF')
  apply associated_of_dvd_dvd
  · rw [(hass _ _).dvd_iff_dvd_right]
    apply EuclideanDomain.dvd_gcd
    · exact psi_dvd p ((hass F G).dvd.trans (EuclideanDomain.gcd_dvd_left F G))
    · exact psi_dvd p ((hass F G).dvd.trans (EuclideanDomain.gcd_dvd_right F G))
  · -- Bézout
    have h1 : Psi p (EuclideanDomain.gcd F G)
        = Psi p (F * EuclideanDomain.gcdA F G) + Psi p (G * EuclideanDomain.gcdB F G) := by
      rw [← psi_add, ← EuclideanDomain.gcd_eq_gcd_ab]
    have h2 : mgcd p (Psi p F) (Psi p G) ∣ Psi p (EuclideanDomain.gcd F G) := by
      rw [h1]
      apply dvd_add
      · exact ((hass _ _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)).trans
          (psi_dvd p (dvd_mul_right _ _))
      · exact ((hass _ _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)).trans
          (psi_dvd p (dvd_mul_right _ _))
    exact h2.trans (psi_dvd p (hass F G).symm.dvd)

#print axioms tst2016_p3
