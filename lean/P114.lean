import Mathlib

open Finset

/-- The key estimate. The terms with indices `e 0 < e 1 < ... < e 11` of a geometric sequence with
ratio `u / v` in lowest terms, all in one residue class modulo `d`, spread over at least `2047 d`. -/
lemma spread (d u v g E : ℕ) (e : ℕ → ℕ) (hg : 0 < g) (hv : 0 < v) (huv : v < u)
    (hcop : u.Coprime v) (he : StrictMono e) (he0 : e 0 = 0) (heE : e 11 = E)
    (hd : ∀ i < 11, (d : ℤ) ∣ (g : ℤ) * u ^ e (i + 1) * v ^ (E - e (i + 1))
      - (g : ℤ) * u ^ e i * v ^ (E - e i)) :
    (2047 * d : ℤ) ≤ (g : ℤ) * u ^ E - (g : ℤ) * v ^ E := by
  have heE' : ∀ i ≤ 11, e i ≤ E := fun i hi => heE ▸ he.monotone hi
  have hei : ∀ i, i ≤ e i := fun i => he.le_apply
  -- step 4: the gaps
  have hgap : ∀ i < 11, (g : ℤ) * u ^ e (i + 1) * v ^ (E - e (i + 1))
      - (g : ℤ) * u ^ e i * v ^ (E - e i)
      = g * (u ^ e i * v ^ (E - e (i + 1)) * (u ^ (e (i + 1) - e i) - v ^ (e (i + 1) - e i))) := by
    intro i hi
    have h1 : e i < e (i + 1) := he (Nat.lt_succ_self i)
    have h2 := heE' (i + 1) (by omega)
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt h1
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le h2
    rw [show e (i + 1) - e i = s + 1 by omega, show E - e (i + 1) = w by omega,
      show E - e i = w + (s + 1) by omega, show e (i + 1) = e i + (s + 1) by omega, pow_add, pow_add]
    ring
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · have : (v : ℤ) ^ E ≤ (u : ℤ) ^ E := by
      apply pow_le_pow_left₀ (by positivity); exact_mod_cast huv.le
    have hg' : (0 : ℤ) < g := by exact_mod_cast hg
    push_cast; nlinarith
  -- step 5
  obtain ⟨g', w, t, hg'pos, hwt, hgw, hdt⟩ := Nat.exists_coprime' (m := g) (n := d)
    (Nat.gcd_pos_of_pos_left _ hg)
  have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have htG : ∀ i < 11, (t : ℤ) ∣
      u ^ e i * v ^ (E - e (i + 1)) * (u ^ (e (i + 1) - e i) - v ^ (e (i + 1) - e i)) := by
    intro i hi
    have h1 := hd i hi
    rw [hgap i hi, hgw, hdt] at h1
    push_cast at h1
    rw [mul_right_comm, mul_comm (t : ℤ) g', mul_comm (w : ℤ), mul_assoc] at h1
    have h2 : (t : ℤ) ∣ w * (u ^ e i * v ^ (E - e (i + 1))
        * (u ^ (e (i + 1) - e i) - v ^ (e (i + 1) - e i))) := by
      apply Int.dvd_of_mul_dvd_mul_left (a := (g' : ℤ)) (by exact_mod_cast hg'pos.ne')
      convert h1 using 1; ring
    exact (Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Nat.coprime_comm] using hwt.symm)).dvd_of_dvd_mul_left h2
  have hcopZ : IsCoprime (u : ℤ) (v : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  -- step 6
  have htv : IsCoprime (t : ℤ) (v : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hq1 : (q : ℤ) ∣ t := (Int.natCast_dvd_natCast.2 hqd).trans (Int.gcd_dvd_left ..)
    have hq2 : (q : ℤ) ∣ v := (Int.natCast_dvd_natCast.2 hqd).trans (Int.gcd_dvd_right ..)
    have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
    have h1 := hq1.trans (htG 10 (by norm_num))
    have h3 : e 10 < e 11 := he (by norm_num)
    rw [show E - e (10 + 1) = 0 by simp [heE], pow_zero, mul_one] at h1
    have h4 : (q : ℤ) ∣ (v : ℤ) ^ (e (10 + 1) - e 10) := dvd_pow hq2 (by simp; omega)
    have h5 : (q : ℤ) ∣ u := by
      rcases hqZ.dvd_or_dvd h1 with h | h
      · exact hqZ.dvd_of_dvd_pow h
      · exact hqZ.dvd_of_dvd_pow ((dvd_sub_left h4).1 h)
    exact hqZ.not_isUnit (hcopZ.isUnit_of_dvd' h5 hq2)
  have htu : IsCoprime (t : ℤ) (u : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hq1 : (q : ℤ) ∣ t := (Int.natCast_dvd_natCast.2 hqd).trans (Int.gcd_dvd_left ..)
    have hq2 : (q : ℤ) ∣ u := (Int.natCast_dvd_natCast.2 hqd).trans (Int.gcd_dvd_right ..)
    have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
    have h1 := hq1.trans (htG 0 (by norm_num))
    have h3 : e 0 < e 1 := he (by norm_num)
    rw [he0, pow_zero, one_mul] at h1
    have h4 : (q : ℤ) ∣ (u : ℤ) ^ (e (0 + 1) - 0) := dvd_pow hq2 (by simp; omega)
    have h5 : (q : ℤ) ∣ v := by
      rcases hqZ.dvd_or_dvd h1 with h | h
      · exact hqZ.dvd_of_dvd_pow h
      · exact hqZ.dvd_of_dvd_pow ((dvd_sub_right h4).1 h)
    exact hqZ.not_isUnit (hcopZ.isUnit_of_dvd' hq2 h5)
  -- step 7
  have hu2 : (2 : ℤ) ≤ u := by exact_mod_cast (by omega : 2 ≤ u)
  have hv1 : (1 : ℤ) ≤ v := by exact_mod_cast hv
  have hdg : (d : ℤ) ≤ g * t := by
    have : d ≤ g * t := by
      rw [hdt, hgw, mul_comm t g']; exact Nat.mul_le_mul_right t (Nat.le_mul_of_pos_left g' hw)
    exact_mod_cast this
  have hstep : ∀ i < 11, (d : ℤ) * 2 ^ i ≤ (g : ℤ) * u ^ e (i + 1) * v ^ (E - e (i + 1))
      - (g : ℤ) * u ^ e i * v ^ (E - e i) := by
    intro i hi
    rw [hgap i hi]
    have h1 : e i < e (i + 1) := he (Nat.lt_succ_self i)
    have h2 : (t : ℤ) ∣ u ^ (e (i + 1) - e i) - v ^ (e (i + 1) - e i) :=
      ((htu.pow_right).mul_right (htv.pow_right)).dvd_of_dvd_mul_left (htG i hi)
    have h3 : (0 : ℤ) < u ^ (e (i + 1) - e i) - v ^ (e (i + 1) - e i) := by
      apply sub_pos.2
      apply pow_lt_pow_left₀ (by exact_mod_cast huv) (by positivity) (by omega)
    have h4 := Int.le_of_dvd h3 h2
    have h5 : (2 : ℤ) ^ i ≤ u ^ e i := calc
      (2 : ℤ) ^ i ≤ 2 ^ e i := pow_le_pow_right₀ (by norm_num) (hei i)
      _ ≤ u ^ e i := pow_le_pow_left₀ (by norm_num) hu2 _
    have h6 : (1 : ℤ) ≤ (v : ℤ) ^ (E - e (i + 1)) := one_le_pow₀ hv1
    have h7 : (2 : ℤ) ^ i ≤ u ^ e i * v ^ (E - e (i + 1)) := by nlinarith [pow_pos (by norm_num : (0:ℤ) < 2) i]
    have ht' : (0 : ℤ) < t := by exact_mod_cast ht
    have hg' : (0 : ℤ) < g := by exact_mod_cast hg
    calc (d : ℤ) * 2 ^ i ≤ (g * t) * 2 ^ i := by gcongr
      _ = g * (2 ^ i * t) := by ring
      _ ≤ _ := by gcongr
  -- step 8
  have hsum : ∀ i ≤ 11, (d : ℤ) * (2 ^ i - 1) ≤ (g : ℤ) * u ^ e i * v ^ (E - e i) - (g : ℤ) * v ^ E := by
    intro i
    induction i with
    | zero => intro _; simp [he0]
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := hstep i (by omega)
      rw [pow_succ]; linarith
  have h := hsum 11 le_rfl
  rw [heE, Nat.sub_self, pow_zero, mul_one] at h
  linarith

/-- The upper bound, for sequences of any length `L ≤ 2024`. -/
lemma bound (L : ℕ) (hL : L ≤ 2024) (z o : Fin L) (hz : (z : ℕ) = 0) (ho : (o : ℕ) = 1)
    (a b : Fin L → ℕ) (ha : StrictMono a) (hb : StrictMono b)
    (hapos : ∀ i, 0 < a i) (hbpos : ∀ i, 0 < b i) (d : ℤ)
    (hd : ∀ i : Fin L, (a i : ℤ) = a z + (i : ℕ) * d) (r : ℝ)
    (hr : ∀ i : Fin L, (b i : ℝ) = b z * r ^ (i : ℕ)) (c : ℕ)
    (hcc : c = (univ.image a ∩ univ.image b).card) : c ≤ 11 := by
  by_contra hlt
  push Not at hlt
  -- the indices of the common terms in the geometric sequence
  set T : Finset (Fin L) := univ.filter (fun i => ∃ j, a j = b i) with hT
  have hTc : T.card = c := by
    rw [hcc]
    rw [← card_image_of_injective T hb.injective]
    congr 1
    ext x
    simp only [hT, mem_image, mem_filter, mem_univ, true_and, mem_inter]
    constructor
    · rintro ⟨i, ⟨j, hj⟩, rfl⟩; exact ⟨⟨j, hj⟩, ⟨i, rfl⟩⟩
    · rintro ⟨⟨j, hj⟩, ⟨i, rfl⟩⟩; exact ⟨i, ⟨j, hj⟩, rfl⟩
  obtain ⟨T', hT'T, hT'c⟩ := exists_subset_card_eq (n := 12) (s := T) (by omega)
  obtain ⟨φ, hφ, hφT⟩ : ∃ φ : Fin 12 → Fin L, StrictMono φ ∧ ∀ i, φ i ∈ T' :=
    ⟨T'.orderEmbOfFin hT'c, (T'.orderEmbOfFin hT'c).strictMono, fun i => orderEmbOfFin_mem _ _ i⟩
  have hcommon : ∀ i, ∃ j, a j = b (φ i) := fun i => (mem_filter.1 (hT'T (hφT i))).2
  choose ψ hψ using hcommon
  -- the ratio
  have hb0 : (0 : ℝ) < b z := by exact_mod_cast hbpos z
  have hb1 := hr o
  have hr' : r = (b o : ℝ) / b z := by
    rw [ho, pow_one] at hb1; rw [hb1]; field_simp
  obtain ⟨h, u, v, hh, huv, hbu, hbv⟩ := Nat.exists_coprime' (m := b o) (n := b z)
    (Nat.gcd_pos_of_pos_left _ (hbpos o))
  have hu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; have := hbpos o; omega)
  have hv : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; have := hbpos z; omega)
  have hvu : v < u := by
    have : b z < b o := hb (by rw [Fin.lt_def]; omega)
    rw [hbu, hbv] at this
    exact Nat.lt_of_mul_lt_mul_right this
  have hruv : r = (u : ℝ) / v := by
    rw [hr', hbu, hbv]; push_cast
    have : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
    have : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hratio : ∀ i j : Fin L, i ≤ j → b j * v ^ ((j : ℕ) - i) = b i * u ^ ((j : ℕ) - i) := by
    intro i j hij
    have h1 : ((b j * v ^ ((j : ℕ) - i) : ℕ) : ℝ) = ((b i * u ^ ((j : ℕ) - i) : ℕ) : ℝ) := by
      push_cast
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show (i : ℕ) ≤ j from hij)
      rw [hr i, hr j, hw, Nat.add_sub_cancel_left, pow_add]
      have : r ^ w * (v : ℝ) ^ w = u ^ w := by rw [← mul_pow, hruv]; congr 1; field_simp
      linear_combination (b z : ℝ) * r ^ (i : ℕ) * this
    exact_mod_cast h1
  -- exponents counted from the first common term
  set E : ℕ := (φ 11 : ℕ) - φ 0 with hE
  have hmono : ∀ i, φ 0 ≤ φ i := fun i => hφ.monotone (Fin.zero_le i)
  have hmono' : ∀ i, φ i ≤ φ 11 := fun i => hφ.monotone (Fin.le_last i)
  obtain ⟨g, hg⟩ : v ^ E ∣ b (φ 0) := by
    have h1 := hratio (φ 0) (φ 11) (hmono 11)
    exact (Nat.Coprime.pow E E huv.symm).dvd_of_dvd_mul_right (Dvd.intro_left _ h1)
  have hgpos : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; have := hbpos (φ 0); omega)
  have hterm : ∀ i, b (φ i) = g * u ^ ((φ i : ℕ) - φ 0) * v ^ (E - ((φ i : ℕ) - φ 0)) := by
    intro i
    have h1 := hratio (φ 0) (φ i) (hmono i)
    have h2 : (φ i : ℕ) - φ 0 ≤ E := Nat.sub_le_sub_right (hmono' i) _
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hv ((φ i : ℕ) - φ 0))
    rw [h1, hg]
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le h2
    rw [hw, Nat.add_sub_cancel_left, pow_add]; ring
  -- a strictly increasing extension of the exponents to all natural numbers
  obtain ⟨e, he, heφ⟩ : ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ i : Fin 12, e i = (φ i : ℕ) - φ 0 := by
    refine ⟨fun n => if hn : n < 12 then (φ ⟨n, hn⟩ : ℕ) - φ 0 else L + n, ?_, fun i => by simp⟩
    apply strictMono_nat_of_lt_succ
    intro n
    by_cases h1 : n + 1 < 12
    · have h2 : n < 12 := by omega
      simp only [h1, h2, dite_true]
      have h3 : φ ⟨n, h2⟩ < φ ⟨n + 1, h1⟩ := hφ (by simp)
      have h4 : (φ ⟨n, h2⟩ : ℕ) < φ ⟨n + 1, h1⟩ := h3
      have h5 : (φ 0 : ℕ) ≤ φ ⟨n, h2⟩ := hmono _
      omega
    · simp only [h1, dite_false]
      split_ifs with h2
      · have := (φ ⟨n, h2⟩).2; omega
      · omega
  have hdpos : 0 < d := by
    have h1 : a z < a o := ha (by rw [Fin.lt_def]; omega)
    have h2 := hd o
    rw [ho] at h2
    push_cast at h2; omega
  have hval : ∀ i : Fin 12, (g : ℤ) * u ^ e i * v ^ (E - e i) = a z + (ψ i : ℕ) * d := by
    intro i
    rw [← hd, hψ, hterm, heφ]; push_cast; ring
  have key := spread d.toNat u v g E e hgpos hv hvu huv he
    (by have := heφ 0; simpa using this) (heφ 11) (by
      intro i hi
      rw [Int.toNat_of_nonneg hdpos.le]
      have h1 := hval ⟨i, by omega⟩
      have h2 := hval ⟨i + 1, by omega⟩
      simp only at h1 h2
      rw [h1, h2]
      exact ⟨(ψ ⟨i + 1, by omega⟩ : ℕ) - (ψ ⟨i, by omega⟩ : ℕ), by ring⟩)
  rw [Int.toNat_of_nonneg hdpos.le] at key
  have h0 := hval 0
  have h11 := hval 11
  have e0 : e ((0 : Fin 12) : ℕ) = 0 := by rw [heφ]; simp
  have e11 : e ((11 : Fin 12) : ℕ) = E := heφ 11
  rw [e0, pow_zero, mul_one, Nat.sub_zero] at h0
  rw [e11, Nat.sub_self, pow_zero, mul_one] at h11
  rw [h0, h11] at key
  have h5 : ((ψ 11 : ℕ) : ℤ) ≤ 2023 := by have := (ψ 11).2; omega
  have h6 : (0 : ℤ) ≤ ((ψ 0 : ℕ) : ℤ) := by positivity
  nlinarith

/-- USA TST 2024 Problem 5. Let `a` be a strictly increasing arithmetic sequence and `b` a strictly
increasing geometric sequence, both of length 2024 and with positive integer terms. The maximum possible
number of integers that appear in both sequences is `11`. The ratio of `b` may be any real number. -/
theorem tst2024_p5 :
    IsGreatest {c : ℕ | ∃ a b : Fin 2024 → ℕ, StrictMono a ∧ StrictMono b ∧
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      (∃ d : ℤ, ∀ i : Fin 2024, (a i : ℤ) = a 0 + (i : ℕ) * d) ∧
      (∃ r : ℝ, ∀ i : Fin 2024, (b i : ℝ) = b 0 * r ^ (i : ℕ)) ∧
      c = (univ.image a ∩ univ.image b).card} 11 := by
  constructor
  · refine ⟨fun i => i + 1, fun i => 2 ^ (i : ℕ), ?_, ?_, ?_, ?_, ⟨1, ?_⟩, ⟨2, ?_⟩, ?_⟩
    · intro i j h; simpa using h
    · intro i j h; exact Nat.pow_lt_pow_right (by norm_num) h
    · intro i; simp
    · intro i; positivity
    · intro i; simp; ring
    · intro i; simp
    · have : (univ.image (fun i : Fin 2024 => (i : ℕ) + 1) ∩ univ.image (fun i : Fin 2024 => 2 ^ (i : ℕ)))
          = (range 11).image (2 ^ ·) := by
        ext x
        simp only [mem_inter, mem_image, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
          refine ⟨j, ?_, hj⟩
          by_contra h
          have h1 : 2 ^ 11 ≤ 2 ^ (j : ℕ) := Nat.pow_le_pow_right (by norm_num) (not_lt.1 h)
          have := i.2
          omega
        · rintro ⟨j, hj, rfl⟩
          have h1 : 2 ^ j ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 : 0 < 2 ^ j := by positivity
          exact ⟨⟨⟨2 ^ j - 1, lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt h1 (by norm_num))⟩, Nat.sub_add_cancel h2⟩,
            ⟨⟨j, by omega⟩, rfl⟩⟩
      rw [this, card_image_of_injective _ (Nat.pow_right_injective le_rfl), card_range]
  · rintro c ⟨a, b, ha, hb, hapos, hbpos, ⟨d, hd⟩, ⟨r, hr⟩, hcc⟩
    exact bound 2024 le_rfl 0 1 rfl rfl a b ha hb hapos hbpos d hd r hr c hcc

#print axioms tst2024_p5
