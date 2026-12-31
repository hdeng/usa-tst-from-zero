import Mathlib

open Finset

/-- A good set: the difference of any two different elements divides both of them (over the
integers) and divides no other element. -/
def Good (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    ((a : ℤ) - b ∣ a) ∧ ((a : ℤ) - b ∣ b) ∧ ∀ c ∈ S, c ≠ a → c ≠ b → ¬ ((a : ℤ) - b ∣ c)

/-- One more element: from a good set with all elements at least `2`, multiply by `M`, add the new
element `1`, and slide by `c`. -/
lemma extend (S : Finset ℕ) (hS : Good S) (h2 : ∀ a ∈ S, 2 ≤ a) :
    ∃ T : Finset ℕ, T.card = S.card + 1 ∧ Good T ∧ ∀ a ∈ T, 2 ≤ a := by
  classical
  -- `M` is a common multiple of all differences, and at least `2`
  obtain ⟨M, hM2, hM⟩ : ∃ M : ℕ, 2 ≤ M ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ((a : ℤ) - b) ∣ M := by
    let g : ℕ × ℕ → ℕ := fun p => if p.1 = p.2 then 1 else ((p.1 : ℤ) - p.2).natAbs
    have hg : ∀ p, 0 < g p := by
      intro p
      simp only [g]
      split_ifs with h
      · exact one_pos
      · exact Int.natAbs_pos.2 (sub_ne_zero.2 (by exact_mod_cast h))
    refine ⟨2 * ∏ p ∈ S ×ˢ S, g p, ?_, fun a ha b hb hab => ?_⟩
    · have := Finset.prod_pos (s := S ×ˢ S) (f := g) (fun p _ => hg p)
      omega
    · have h1 : g (a, b) ∣ ∏ p ∈ S ×ˢ S, g p := dvd_prod_of_mem g (mk_mem_product ha hb)
      have h3 : g (a, b) = ((a : ℤ) - b).natAbs := ite_eq_right hab
      rw [h3] at h1
      exact Int.natAbs_dvd.1 (by exact_mod_cast Dvd.dvd.mul_left h1 2)
  -- the distances `d a = M a - 1` have no factor in common with `M`
  have hd3 : ∀ a ∈ S, 3 ≤ M * a - 1 := by
    intro a ha
    have := Nat.mul_le_mul hM2 (h2 a ha)
    omega
  have hdc : ∀ a ∈ S, Nat.Coprime (M * a - 1) M := by
    intro a ha
    have h1 := hd3 a ha
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.dvd_one]
    have h3 : M * a - (M * a - 1) = 1 := by omega
    have h4 : Nat.gcd (M * a - 1) M ∣ M * a := Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) _
    have h5 := Nat.dvd_sub h4 (Nat.gcd_dvd_left (M * a - 1) M)
    rwa [h3] at h5
  set D := ∏ a ∈ S, (M * a - 1) with hD
  have hDpos : 0 < D := Finset.prod_pos (fun a ha => by have := hd3 a ha; omega)
  have hcop : Nat.Coprime (M ^ 2) D :=
    (Nat.Coprime.prod_left (fun a ha => (hdc a ha).pow_right 2)).symm
  -- Chinese remainder theorem
  obtain ⟨c, hcM, hcD, hcpos⟩ : ∃ c : ℕ, M ^ 2 ∣ c ∧ D ∣ c + 1 ∧ 0 < c := by
    obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcop 0 (D - 1)
    refine ⟨c + M ^ 2 * D, ?_, ?_, by positivity⟩
    · exact dvd_add ((Nat.modEq_zero_iff_dvd).1 hc1) (dvd_mul_right _ _)
    · have h1 : c + 1 ≡ D - 1 + 1 [MOD D] := hc2.add_right 1
      rw [Nat.sub_add_cancel hDpos] at h1
      have h3 : D ∣ c + 1 := (Nat.modEq_zero_iff_dvd).1 (h1.trans (by simp [Nat.ModEq]))
      rw [show c + M ^ 2 * D + 1 = (c + 1) + M ^ 2 * D by ring]
      exact dvd_add h3 (dvd_mul_left _ _)
  have hdD : ∀ a ∈ S, ((M : ℤ) * a - 1) ∣ (c : ℤ) + 1 := by
    intro a ha
    have h1 : M * a - 1 ∣ c + 1 := dvd_trans (dvd_prod_of_mem (fun a => M * a - 1) ha) hcD
    have h3 := hd3 a ha
    have h4 : ((M * a - 1 : ℕ) : ℤ) = (M : ℤ) * a - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h4]; exact_mod_cast h1
  have hM0' : M ≠ 0 := by omega
  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM0'
  have hinj : Function.Injective (fun a : ℕ => M * a + c) := by
    intro a b hab
    have : M * a = M * b := Nat.add_right_cancel hab
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hnew : 1 + c ∉ S.image (fun a => M * a + c) := by
    intro h
    obtain ⟨a, ha, h⟩ := mem_image.1 h
    have := hd3 a ha
    omega
  have hcMZ : (M : ℤ) ^ 2 ∣ c := by exact_mod_cast hcM
  -- facts about an old pair
  have old1 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (M : ℤ) * (a - b) ∣ c := by
    intro a ha b hb hab
    refine dvd_trans ?_ hcMZ
    rw [sq]; exact mul_dvd_mul_left _ (hM a ha b hb hab)
  have hMc : (M : ℤ) ∣ c := dvd_trans (dvd_pow_self _ two_ne_zero) hcMZ
  -- facts about a new pair
  have new1 : ∀ a ∈ S, ∀ k ∈ S, k ≠ a → ¬ ((M : ℤ) * a - 1 ∣ (M : ℤ) * k + c) := by
    intro a ha k hk hka h
    have hcopZ : IsCoprime ((M : ℤ) * a - 1) (M : ℤ) := ⟨-1, a, by ring⟩
    have h1 : (M : ℤ) * a - 1 ∣ M * (k - a) := by
      have h3 : (M : ℤ) * (k - a) = (M * k + c) - (c + 1) - (M * a - 1) := by ring
      rw [h3]; exact dvd_sub (dvd_sub h (hdD a ha)) dvd_rfl
    have h4 : (M : ℤ) * a - 1 ∣ M := dvd_trans (hcopZ.dvd_of_dvd_mul_left h1) (hM k hk a ha hka)
    have h5 : IsUnit ((M : ℤ) * a - 1) := hcopZ.isUnit_of_dvd' dvd_rfl h4
    have h6 : (3 : ℤ) ≤ M * a - 1 := by
      have := hd3 a ha
      have h7 : 4 ≤ M * a := by omega
      have : (4 : ℤ) ≤ M * a := by exact_mod_cast h7
      linarith
    rcases Int.isUnit_iff.1 h5 with h | h <;> omega
  refine ⟨insert (1 + c) (S.image (fun a => M * a + c)), ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hnew, card_image_of_injective _ hinj]
  · -- the new set is good
    have newpair : ∀ a ∈ S, ((M : ℤ) * a - 1 ∣ (1 + c : ℕ)) ∧ ((M : ℤ) * a - 1 ∣ (M * a + c : ℕ)) ∧
        ∀ e ∈ insert (1 + c) (S.image (fun a => M * a + c)), e ≠ 1 + c → e ≠ M * a + c →
          ¬ ((M : ℤ) * a - 1 ∣ (e : ℤ)) := by
      intro a ha
      refine ⟨?_, ?_, ?_⟩
      · push_cast; rw [add_comm]; exact hdD a ha
      · push_cast
        rw [show (M : ℤ) * a + c = (M * a - 1) + (c + 1) by ring]
        exact dvd_add dvd_rfl (hdD a ha)
      · intro e he h1 h3
        obtain ⟨k, hk, rfl⟩ := mem_image.1 ((mem_insert.1 he).resolve_left h1)
        push_cast
        exact new1 a ha k hk (fun h => h3 (by rw [h]))
    intro x hx y hy hxy
    rcases mem_insert.1 hx with rfl | hx
    · rcases mem_insert.1 hy with rfl | hy
      · exact absurd rfl hxy
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
        obtain ⟨n1, n2, n3⟩ := newpair a ha
        have e : ((1 + c : ℕ) : ℤ) - ((M * a + c : ℕ) : ℤ) = -((M : ℤ) * a - 1) := by push_cast; ring
        rw [e]
        simp only [neg_dvd]
        exact ⟨n1, n2, n3⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      rcases mem_insert.1 hy with rfl | hy
      · obtain ⟨n1, n2, n3⟩ := newpair a ha
        have e : ((M * a + c : ℕ) : ℤ) - ((1 + c : ℕ) : ℤ) = (M : ℤ) * a - 1 := by push_cast; ring
        rw [e]
        exact ⟨n2, n1, fun e he h1 h3 => n3 e he h3 h1⟩
      · obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
        have hab : a ≠ b := fun h => hxy (by rw [h])
        obtain ⟨g1, g2, g3⟩ := hS a ha b hb hab
        have e : ((M * a + c : ℕ) : ℤ) - ((M * b + c : ℕ) : ℤ) = (M : ℤ) * (a - b) := by
          push_cast; ring
        rw [e]
        have hc := old1 a ha b hb hab
        refine ⟨?_, ?_, ?_⟩
        · push_cast; exact dvd_add (mul_dvd_mul_left _ g1) hc
        · push_cast; exact dvd_add (mul_dvd_mul_left _ g2) hc
        · intro x hx h1 h3 h
          rcases mem_insert.1 hx with rfl | hx
          · have h4 : (M : ℤ) ∣ 1 := by
              have h5 : (M : ℤ) ∣ ((1 + c : ℕ) : ℤ) := dvd_trans (dvd_mul_right _ _) h
              push_cast at h5
              exact (dvd_add_left hMc).1 h5
            have := Int.le_of_dvd one_pos h4
            omega
          · obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
            push_cast at h
            have h4 := (dvd_add_left hc).1 h
            exact g3 k hk (fun h => h1 (by rw [h])) (fun h => h3 (by rw [h]))
              ((mul_dvd_mul_iff_left hM0).1 h4)
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · omega
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      have := hd3 a ha
      omega

/-- USA TST 2015 Problem 2. For every positive integer `n` there is a set `S` of `n` positive
integers such that for any two different `a, b ∈ S` the difference `a - b` divides `a` and `b` but
none of the other elements of `S`. (Differences are taken in the integers.) -/
theorem tst2015_p2 (n : ℕ) (_hn : 0 < n) :
    ∃ S : Finset ℕ, S.card = n ∧ (∀ a ∈ S, 0 < a) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ((a : ℤ) - b ∣ a) ∧ ((a : ℤ) - b ∣ b) ∧ ∀ c ∈ S, c ≠ a → c ≠ b → ¬ ((a : ℤ) - b ∣ c) := by
  have key : ∀ n : ℕ, ∃ S : Finset ℕ, S.card = n ∧ Good S ∧ ∀ a ∈ S, 2 ≤ a := by
    intro n
    induction n with
    | zero => exact ⟨∅, rfl, by simp [Good], by simp⟩
    | succ n ih =>
      obtain ⟨S, h1, h2, h3⟩ := ih
      obtain ⟨T, t1, t2, t3⟩ := extend S h2 h3
      exact ⟨T, by rw [t1, h1], t2, t3⟩
  obtain ⟨S, h1, h2, h3⟩ := key n
  exact ⟨S, h1, fun a ha => by have := h3 a ha; omega, h2⟩

#print axioms tst2015_p2
