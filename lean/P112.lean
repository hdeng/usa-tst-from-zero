import Mathlib

open Finset

/-- A power q of p for which n leaves a smaller remainder than k (from the digits of n and k). -/
lemma exists_power (p n k : ℕ) (hp : p.Prime) (hkn : k ≤ n) (h : p ∣ n.choose k) :
    ∃ i, 1 ≤ i ∧ n % p ^ i < k % p ^ i := by
  have h1 := hp.emultiplicity_choose hkn (Nat.lt_succ_self (Nat.log p n))
  have h2 : emultiplicity p (n.choose k) ≠ 0 := fun h0 => (emultiplicity_eq_zero.mp h0) h
  rw [h1] at h2
  have h3 : #{i ∈ Ico 1 (Nat.log p n).succ | p ^ i ≤ k % p ^ i + (n - k) % p ^ i} ≠ 0 := by
    intro h0; apply h2; rw [h0]; rfl
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h3)
  rw [mem_filter, mem_Ico] at hi
  refine ⟨i, hi.1.1, ?_⟩
  have hq : 0 < p ^ i := Nat.pow_pos hp.pos
  have e : n % p ^ i = (k % p ^ i + (n - k) % p ^ i) % p ^ i := by
    rw [← Nat.add_mod]; congr 1; omega
  have r1 := Nat.mod_lt k hq
  have r2 := Nat.mod_lt (n - k) hq
  rw [e, Nat.mod_eq_sub_mod hi.2, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Turn wheel b (the numbers bq + 1, …, bq + q) by t steps. -/
def turn (q b t x : ℕ) : ℕ :=
  if (x - 1) / q = b then b * q + ((x - 1) % q + t) % q + 1 else x

lemma turn_block (q b t x : ℕ) (hq : 0 < q) : (turn q b t x - 1) / q = (x - 1) / q := by
  unfold turn
  split_ifs with h
  · rw [Nat.add_sub_cancel, h, mul_comm, Nat.mul_add_div hq,
      Nat.div_eq_of_lt (Nat.mod_lt _ hq), add_zero]
  · rfl

lemma turn_inj (q b t x y : ℕ) (hq : 0 < q) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : turn q b t x = turn q b t y) : x = y := by
  have hb : (x - 1) / q = (y - 1) / q := by
    rw [← turn_block q b t x hq, ← turn_block q b t y hq, h]
  unfold turn at h
  rw [← hb] at h
  split_ifs at h with h1
  · have h2 : ((x - 1) % q + t) % q = ((y - 1) % q + t) % q := by omega
    have h3 : (x - 1) % q ≡ (y - 1) % q [MOD q] := Nat.ModEq.add_right_cancel' t h2
    have h4 : (x - 1) % q = (y - 1) % q := by
      have := h3; unfold Nat.ModEq at this; rwa [Nat.mod_mod, Nat.mod_mod] at this
    have e1 := Nat.div_add_mod (x - 1) q
    have e2 := Nat.div_add_mod (y - 1) q
    rw [hb, h4, e2] at e1
    omega
  · exact h

lemma turn_mem (n q b t x : ℕ) (hq : 0 < q) (hb : b < n / q) (hx : x ∈ Icc 1 n) :
    turn q b t x ∈ Icc 1 n := by
  rw [mem_Icc] at hx ⊢
  unfold turn
  split_ifs
  · have h1 := Nat.mod_lt ((x - 1) % q + t) hq
    have h2 : (b + 1) * q ≤ n / q * q := Nat.mul_le_mul_right q hb
    have h3 := Nat.div_mul_le_self n q
    rw [add_mul, one_mul] at h2
    omega
  · exact hx

lemma turn_cast (q b t x : ℕ) (hx : 1 ≤ x) :
    ((turn q b t x : ℕ) : ZMod q) = x + if (x - 1) / q = b then (t : ZMod q) else 0 := by
  unfold turn
  split_ifs with h
  · have e : (x : ZMod q) = ((x - 1 : ℕ) : ZMod q) + 1 := by
      have : x = (x - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; rfl
    rw [e]
    push_cast
    simp only [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_mod, Nat.cast_add]
    ring
  · rw [add_zero]

/-- The number of chosen elements on wheel b. -/
def cnt (q : ℕ) (S : Finset ℕ) (b : ℕ) : ℕ := #(S.filter fun x => (x - 1) / q = b)

/-- A useful wheel exists. -/
lemma useful (n k q : ℕ) (hq : 0 < q) (h : n % q < k % q) (S : Finset ℕ)
    (hS : S ∈ powersetCard k (Icc 1 n)) : ∃ b, b < n / q ∧ 0 < cnt q S b ∧ cnt q S b < q := by
  rw [mem_powersetCard] at hS
  obtain ⟨hsub, hk⟩ := hS
  have hdm := Nat.div_add_mod n q
  by_contra hno
  push Not at hno
  have hle : ∀ b, cnt q S b ≤ q := by
    intro b
    have : (S.filter fun x => (x - 1) / q = b) ⊆ Icc (q * b + 1) (q * b + q) := by
      intro x hx
      rw [mem_filter] at hx
      have h1 := mem_Icc.mp (hsub hx.1)
      have h2 := Nat.div_add_mod (x - 1) q
      have h3 := Nat.mod_lt (x - 1) hq
      rw [hx.2] at h2
      rw [mem_Icc]; omega
    refine (card_le_card this).trans ?_
    rw [Nat.card_Icc]; omega
  have hlast : cnt q S (n / q) ≤ n % q := by
    have : (S.filter fun x => (x - 1) / q = n / q) ⊆ Icc (q * (n / q) + 1) n := by
      intro x hx
      rw [mem_filter] at hx
      have h1 := mem_Icc.mp (hsub hx.1)
      have h2 := Nat.div_add_mod (x - 1) q
      rw [hx.2] at h2
      rw [mem_Icc]; omega
    refine (card_le_card this).trans ?_
    rw [Nat.card_Icc]; omega
  have hsum : k = ∑ b ∈ range (n / q + 1), cnt q S b := by
    rw [← hk]
    refine card_eq_sum_card_fiberwise fun x hx => ?_
    have h1 := mem_Icc.mp (hsub hx)
    rw [mem_coe, mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  rw [sum_range_succ] at hsum
  have hdiv : q ∣ ∑ b ∈ range (n / q), cnt q S b := by
    refine dvd_sum fun b hb => ?_
    rcases Nat.eq_zero_or_pos (cnt q S b) with h0 | h0
    · rw [h0]; exact dvd_zero q
    · have := hno b (mem_range.mp hb) h0
      rw [le_antisymm (hle b) this]
  obtain ⟨M, hM⟩ := hdiv
  rw [hM] at hsum
  have hr := Nat.mod_lt n hq
  rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (hlast.trans_lt hr)] at h
  omega

/-- The right number of steps: some multiple of c leaves the remainder w = q / p. -/
lemma steps (p i w c : ℕ) (hp : p.Prime) (hw : p ^ (i + 1) = p * w) (hc : 0 < c)
    (hcq : c < p ^ (i + 1)) : ∃ t : ℕ, ((c * t : ℕ) : ZMod (p ^ (i + 1))) = w := by
  have hq : 0 < p ^ (i + 1) := Nat.pow_pos hp.pos
  have : NeZero (p ^ (i + 1)) := ⟨hq.ne'⟩
  have hww : w = p ^ i := by
    rw [pow_succ, mul_comm] at hw
    exact (Nat.eq_of_mul_eq_mul_left hp.pos hw).symm
  obtain ⟨e, he, hg⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right c (p ^ (i + 1)))
  have hlt : p ^ e < p ^ (i + 1) := by
    rw [← hg]; exact (Nat.gcd_le_left _ hc).trans_lt hcq
  have hei : e < i + 1 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  obtain ⟨m, hm⟩ : p ^ e ∣ w := by rw [hww]; exact pow_dvd_pow p (by omega)
  have hb := Nat.gcd_eq_gcd_ab c (p ^ (i + 1))
  have hb' : ((Nat.gcd c (p ^ (i + 1)) : ℕ) : ZMod (p ^ (i + 1))) =
      c * ((Nat.gcdA c (p ^ (i + 1)) : ℤ) : ZMod (p ^ (i + 1))) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ (i + 1))) hb
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at this
    exact this
  refine ⟨(((Nat.gcdA c (p ^ (i + 1)) : ℤ) : ZMod (p ^ (i + 1))) * m).val, ?_⟩
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc, ← hb', hg, hm, Nat.cast_mul]

/-- USA TST 2024 Problem 3. Let n > k ≥ 1 and let p be a prime dividing C(n, k). The k-element
subsets of {1, …, n} can be split into p classes (numbered by `Fin p`) of equal size such that two
subsets with the same sum of elements are always in the same class. -/
theorem tst2024_p3 (n k p : ℕ) (_hk : 1 ≤ k) (hkn : k < n) (hp : p.Prime) (h : p ∣ n.choose k) :
    ∃ cls : Finset ℕ → Fin p,
      (∀ S ∈ powersetCard k (Icc 1 n), ∀ T ∈ powersetCard k (Icc 1 n),
        ∑ x ∈ S, x = ∑ x ∈ T, x → cls S = cls T) ∧
      ∀ i j : Fin p, #{S ∈ powersetCard k (Icc 1 n) | cls S = i} =
        #{S ∈ powersetCard k (Icc 1 n) | cls S = j} := by
  classical
  obtain ⟨i', hi', hrem⟩ := exists_power p n k hp hkn.le h
  obtain ⟨i, rfl⟩ : ∃ i, i' = i + 1 := ⟨i' - 1, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, p ^ (i + 1) = p * w := ⟨p ^ i, by rw [pow_succ, mul_comm]⟩
  have hq : 0 < p ^ (i + 1) := Nat.pow_pos hp.pos
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, mul_zero] at hw; omega
    · exact h0
  have hst : ∀ c, ∃ t : ℕ, 0 < c → c < p ^ (i + 1) →
      ((c * t : ℕ) : ZMod (p ^ (i + 1))) = w := by
    intro c
    by_cases hc : 0 < c ∧ c < p ^ (i + 1)
    · obtain ⟨t, ht⟩ := steps p i w c hp hw hc.1 hc.2
      exact ⟨t, fun _ _ => ht⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose t ht using hst
  generalize hqq : p ^ (i + 1) = q at *
  -- the wheel that is turned depends only on the numbers of chosen elements
  let wheel : (ℕ → ℕ) → ℕ := fun g =>
    if h : ∃ b, b < n / q ∧ 0 < g b ∧ g b < q then h.choose else 0
  have hwheel : ∀ S ∈ powersetCard k (Icc 1 n), wheel (cnt q S) < n / q ∧
      0 < cnt q S (wheel (cnt q S)) ∧ cnt q S (wheel (cnt q S)) < q := by
    intro S hS
    have hu := useful n k q hq hrem S hS
    have e : wheel (cnt q S) = hu.choose := (dite_eq_left hu)
    rw [e]; exact hu.choose_spec
  let F : Finset ℕ → Finset ℕ := fun S =>
    S.image (turn q (wheel (cnt q S)) (t (cnt q S (wheel (cnt q S)))))
  have pos : ∀ S ∈ powersetCard k (Icc 1 n), ∀ x ∈ S, 1 ≤ x := fun S hS x hx =>
    (mem_Icc.mp ((mem_powersetCard.mp hS).1 hx)).1
  have injS : ∀ S ∈ powersetCard k (Icc 1 n), ∀ b s, Set.InjOn (turn q b s) S :=
    fun S hS b s x hx y hy e => turn_inj q b s x y hq (pos S hS x hx) (pos S hS y hy) e
  have hFmem : ∀ S ∈ powersetCard k (Icc 1 n), F S ∈ powersetCard k (Icc 1 n) := by
    intro S hS
    have h1 := mem_powersetCard.mp hS
    rw [mem_powersetCard]
    constructor
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact turn_mem n q _ _ x hq (hwheel S hS).1 (h1.1 hx)
    · rw [card_image_of_injOn (injS S hS _ _)]; exact h1.2
  have hFcnt : ∀ S ∈ powersetCard k (Icc 1 n), cnt q (F S) = cnt q S := by
    intro S hS
    funext b
    unfold cnt
    rw [filter_image, card_image_of_injOn]
    · congr 1
      ext x
      simp only [mem_filter, turn_block _ _ _ _ hq]
    · exact (injS S hS _ _).mono (by intro x hx; exact (mem_filter.mp hx).1)
  have hFinj : ∀ S ∈ powersetCard k (Icc 1 n), ∀ T ∈ powersetCard k (Icc 1 n),
      F S = F T → S = T := by
    intro S hS T hT e
    have hc : cnt q S = cnt q T := by rw [← hFcnt S hS, ← hFcnt T hT, e]
    simp only [F, hc] at e
    ext x
    constructor
    · intro hx
      have : turn q (wheel (cnt q T)) (t (cnt q T (wheel (cnt q T)))) x ∈
          T.image (turn q (wheel (cnt q T)) (t (cnt q T (wheel (cnt q T))))) := by
        rw [← e]; exact mem_image_of_mem _ hx
      obtain ⟨y, hy, hxy⟩ := mem_image.mp this
      rwa [← turn_inj q _ _ y x hq (pos T hT y hy) (pos S hS x hx) hxy]
    · intro hx
      have : turn q (wheel (cnt q T)) (t (cnt q T (wheel (cnt q T)))) x ∈
          S.image (turn q (wheel (cnt q T)) (t (cnt q T (wheel (cnt q T))))) := by
        rw [e]; exact mem_image_of_mem _ hx
      obtain ⟨y, hy, hxy⟩ := mem_image.mp this
      rwa [← turn_inj q _ _ y x hq (pos S hS y hy) (pos T hT x hx) hxy]
  have hFsum : ∀ S ∈ powersetCard k (Icc 1 n), ∑ x ∈ F S, x ≡ ∑ x ∈ S, x + w [MOD q] := by
    intro S hS
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [F]
    rw [sum_image (injS S hS _ _)]
    push_cast
    rw [sum_congr rfl fun x hx => turn_cast q _ _ x (pos S hS x hx), sum_add_distrib,
      ← sum_filter, sum_const, nsmul_eq_mul]
    congr 1
    have := ht _ (hwheel S hS).2.1 (hwheel S hS).2.2
    rw [Nat.cast_mul] at this
    exact this
  -- classes
  let r : Finset ℕ → ℕ := fun S => (∑ x ∈ S, x) / w % p
  have hr : ∀ S ∈ powersetCard k (Icc 1 n), r (F S) = (r S + 1) % p := by
    intro S hS
    have h1 := hFsum S hS
    unfold Nat.ModEq at h1
    rw [hw, mul_comm p w] at h1
    simp only [r]
    rw [← Nat.mod_mul_right_div_self, h1, Nat.mod_mul_right_div_self, Nat.add_div_right _ hw0,
      Nat.mod_add_mod]
  let f : ℕ → ℕ := fun j => #((powersetCard k (Icc 1 n)).filter fun S => r S = j)
  have hstep : ∀ j, f j ≤ f ((j + 1) % p) := by
    intro j
    refine card_le_card_of_injOn F ?_ ?_
    · intro S hS
      rw [mem_coe, mem_filter] at hS ⊢
      exact ⟨hFmem S hS.1, by rw [hr S hS.1, hS.2]⟩
    · intro S hS T hT e
      rw [mem_coe, mem_filter] at hS hT
      exact hFinj S hS.1 T hT.1 e
  have hup : ∀ d j, j + d < p → f j ≤ f (j + d) := by
    intro d
    induction d with
    | zero => intro j _; exact le_rfl
    | succ d ih =>
      intro j hj
      refine (ih j (by omega)).trans ((hstep _).trans_eq ?_)
      rw [Nat.mod_eq_of_lt (by omega)]; rfl
  have hall : ∀ j < p, f j = f 0 := by
    intro j hj
    have hp1 := hp.pos
    apply le_antisymm
    · have h1 := hup (p - 1 - j) j (by omega)
      rw [show j + (p - 1 - j) = p - 1 by omega] at h1
      have h2 := hstep (p - 1)
      rw [Nat.sub_add_cancel hp1, Nat.mod_self] at h2
      exact h1.trans h2
    · have := hup j 0 (by omega)
      rwa [zero_add] at this
  refine ⟨fun S => ⟨r S, Nat.mod_lt _ hp.pos⟩, ?_, ?_⟩
  · intro S _ T _ e
    apply Fin.ext
    simp only [r, e]
  · intro a b
    have key : ∀ a : Fin p, #{S ∈ powersetCard k (Icc 1 n) |
        (⟨r S, Nat.mod_lt _ hp.pos⟩ : Fin p) = a} = f a := by
      intro a
      simp only [f, Fin.ext_iff]
    rw [key, key, hall a a.2, hall b b.2]

#print axioms tst2024_p3
