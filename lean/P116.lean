import Mathlib

open Finset

/-- A secret of Banana: a prime p < 100 and a nonconstant function with f (x + p) = f x. -/
def Secret (p : ℕ) (f : ℤ → ℤ) : Prop :=
  p.Prime ∧ p < 100 ∧ (∃ a b, f a ≠ f b) ∧ ∀ x, f (x + p) = f x

lemma per_mul {f : ℤ → ℤ} {p : ℕ} (h : ∀ x, f (x + p) = f x) (x k : ℤ) : f (x + p * k) = f x := by
  have h' : Function.Periodic f (p : ℤ) := h
  have := h'.int_mul k x
  rwa [mul_comm] at this

lemma per_mod {f : ℤ → ℤ} {p : ℕ} (h : ∀ x, f (x + p) = f x) {x y : ℤ} (hxy : x % p = y % p) :
    f x = f y := by
  have h1 := per_mul h (x % p) (x / p)
  have h2 := per_mul h (y % p) (y / p)
  rw [Int.emod_add_mul_ediv] at h1 h2
  rw [h1, h2, hxy]

/-- A row of at least p + q - 1 values with two coprime periods p and q is constant. -/
lemma two_periods : ∀ s p q N : ℕ, p + q = s → 0 < p → 0 < q → Nat.Coprime p q → p + q ≤ N + 1 →
    ∀ w : ℕ → ℤ, (∀ i, i + p < N → w (i + p) = w i) → (∀ i, i + q < N → w (i + q) = w i) →
    ∀ i < N, w i = w 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    -- the case p < q
    have main : ∀ p q N : ℕ, p + q = s → 0 < p → p < q → Nat.Coprime p q → p + q ≤ N + 1 →
        ∀ w : ℕ → ℤ, (∀ i, i + p < N → w (i + p) = w i) → (∀ i, i + q < N → w (i + q) = w i) →
        ∀ i < N, w i = w 0 := by
      intro p q N hs hp hpq hc hN w h1 h2 i hi
      have hrec := ih (p + (q - p)) (by omega) p (q - p) (N - p) rfl hp (by omega)
        ((Nat.coprime_sub_self_right hpq.le).mpr hc) (by omega) w
        (fun i hi => h1 i (by omega)) (fun i hi => by
          rw [← h2 i (by omega), ← h1 (i + (q - p)) (by omega)]; congr 1; omega)
      by_cases h : i < N - p
      · exact hrec i h
      · have := h1 (i - p) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        rw [this]; exact hrec _ (by omega)
    intro p q N hs hp hq hc hN w h1 h2
    rcases lt_trichotomy p q with h | h | h
    · exact main p q N hs hp h hc hN w h1 h2
    · subst h
      have : p = 1 := by simpa using hc
      subst this
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ihi => intro hi; rw [h1 i hi]; exact ihi (by omega)
    · exact main q p N (by omega) hq h hc.symm (by omega) w h2 h1

/-- Equal answers on the list 0, 97, …, 170 · 97 force equal primes. -/
lemma list_good (p q : ℕ) (f g : ℤ → ℤ) (hf : Secret p f) (hg : Secret q g)
    (h : ∀ k : ℕ, k < 171 → f (97 * k) = g (97 * k)) (hpq : p < q) : False := by
  obtain ⟨pp, p1, ⟨a, b, hab⟩, pf⟩ := hf
  obtain ⟨pq, q1, -, pg⟩ := hg
  -- the answers are not all equal, because p < 97
  have hp97 : p < 97 := by
    by_contra hlt
    have : q = 98 ∨ q = 99 := by omega
    rcases this with rfl | rfl <;> revert pq <;> norm_num
  have all : ¬ ∀ k : ℕ, k < 171 → f (97 * k) = f 0 := by
    intro hall
    have hcop : IsCoprime (97 : ℤ) (p : ℤ) := by
      have : Nat.Coprime 97 p :=
        (Nat.coprime_primes (by norm_num) pp).mpr (by omega)
      exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
    obtain ⟨u, v, huv⟩ := hcop
    have p0 : (0 : ℤ) < p := by exact_mod_cast pp.pos
    have : ∀ z, f z = f 0 := by
      intro z
      have r0 := Int.emod_nonneg (u * z) p0.ne'
      have r1 := Int.emod_lt_of_pos (u * z) p0
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le r0
      rw [← hall k (by omega)]
      apply per_mod pf
      apply Int.ModEq.symm
      rw [← hk]
      calc 97 * (u * z % p) ≡ 97 * (u * z) [ZMOD p] := (Int.mod_modEq _ _).mul_left _
        _ = z + p * (- v * z) := by linear_combination z * huv
        _ ≡ z [ZMOD p] := by simp [Int.ModEq]
    exact hab ((this a).trans (this b).symm)
  by_cases hq97 : q = 97
  · subst hq97
    apply all
    intro k hk
    rw [h k hk, show (97 : ℤ) * k = 0 + (97 : ℕ) * k by push_cast; ring, per_mul pg]
    have := h 0 (by norm_num)
    simpa using this.symm
  · have q89 : q ≤ 89 := by
      by_contra hlt
      have : q = 90 ∨ q = 91 ∨ q = 92 ∨ q = 93 ∨ q = 94 ∨ q = 95 ∨ q = 96 ∨ q = 98 ∨ q = 99 := by
        omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        revert pq <;> norm_num
    have p83 : p ≤ 83 := by
      by_contra hlt
      have : p = 84 ∨ p = 85 ∨ p = 86 ∨ p = 87 ∨ p = 88 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> revert pp <;> norm_num
    apply all
    intro k hk
    have := two_periods _ p q 171 rfl pp.pos pq.pos
      ((Nat.coprime_primes pp pq).mpr hpq.ne) (by omega) (fun k => f (97 * k))
      (fun i _ => by
        show f _ = f _
        rw [← per_mul pf (97 * i) 97]; congr 1; push_cast; ring)
      (fun i hi => by
        show f _ = f _
        rw [h _ hi, h i (by omega), ← per_mul pg (97 * i) 97]; congr 1; push_cast; ring) k hk
    simpa using this

/-- With at most 170 numbers, two different primes always have secrets with equal answers. -/
lemma confusion (n : ℕ) (hn : n ≤ 170) (x : Fin n → ℤ) :
    ∃ p q f g, p ≠ q ∧ Secret p f ∧ Secret q g ∧ ∀ k, f (x k) = g (x k) := by
  -- two primes with an empty box
  have empty : ∀ p q : ℕ, p.Prime → q.Prime → p < 100 → q < 100 → p ≠ q →
      (∃ r, ∀ k, x k % p ≠ r % p) → (∃ r, ∀ k, x k % q ≠ r % q) →
      ∃ p q f g, p ≠ q ∧ Secret p f ∧ Secret q g ∧ ∀ k, f (x k) = g (x k) := by
    intro p q hp hq p1 q1 hpq ⟨r, hr⟩ ⟨t, ht⟩
    have sec : ∀ p : ℕ, p.Prime → p < 100 → ∀ r : ℤ,
        Secret p (fun z => if z % p = r % p then 1 else 0) := by
      intro p hp p1 r
      refine ⟨hp, p1, ⟨r, r + 1, ?_⟩, fun z => by simp⟩
      have : ¬ (r + 1) % p = r % p := by
        intro h
        have h2 : (p : ℤ) ∣ (r + 1) - r := Int.ModEq.dvd (Int.ModEq.symm h)
        rw [add_sub_cancel_left] at h2
        have := Int.le_of_dvd one_pos h2
        have := hp.two_le
        omega
      simp [this]
    exact ⟨p, q, _, _, hpq, sec p hp p1 r, sec q hq q1 t, fun k => by simp [hr k, ht k]⟩
  -- two primes without an empty box and with p + q ≥ 172
  have full : ∀ p q : ℕ, p.Prime → q.Prime → p < 100 → q < 100 → p ≠ q → 172 ≤ p + q →
      (∀ r, ∃ k, x k % p = r % p) → (∀ r, ∃ k, x k % q = r % q) →
      ∃ p q f g, p ≠ q ∧ Secret p f ∧ Secret q g ∧ ∀ k, f (x k) = g (x k) := by
    intro p q hp hq p1 q1 hpq hsum fp fq
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero q := ⟨hq.ne_zero⟩
    let L : ((ZMod p → ℚ) × (ZMod q → ℚ)) →ₗ[ℚ] ((Fin n → ℚ) × ℚ) :=
      { toFun := fun v => (fun k => v.1 (x k) - v.2 (x k), v.1 0)
        map_add' := by
          intro v w; ext
          · simp; ring
          · simp
        map_smul' := by
          intro c v; ext
          · simp; ring
          · simp }
    have hker : LinearMap.ker L ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, ZMod.card,
        Fintype.card_fin, Module.finrank_self]
      omega
    obtain ⟨⟨F, H⟩, hv, hne⟩ := (Submodule.ne_bot_iff _).mp hker
    rw [LinearMap.mem_ker] at hv
    have h0 : F 0 = 0 := congrArg Prod.snd hv
    have h1 : ∀ k, F (x k) = H (x k) := fun k => by
      have := congrFun (congrArg Prod.fst hv) k
      exact sub_eq_zero.mp this
    have sF : ∀ c : ZMod p, ∃ k, ((x k : ℤ) : ZMod p) = c := by
      intro c
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective c
      obtain ⟨k, hk⟩ := fp z
      exact ⟨k, (ZMod.intCast_eq_intCast_iff _ _ _).mpr hk⟩
    have sH : ∀ c : ZMod q, ∃ k, ((x k : ℤ) : ZMod q) = c := by
      intro c
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective c
      obtain ⟨k, hk⟩ := fq z
      exact ⟨k, (ZMod.intCast_eq_intCast_iff _ _ _).mpr hk⟩
    -- neither pattern is constant
    have cF : ∃ a b, F a ≠ F b := by
      by_contra hc
      push Not at hc
      apply hne
      have hF : F = 0 := funext fun a => (hc a 0).trans h0
      have hH : H = 0 := funext fun a => by
        obtain ⟨k, rfl⟩ := sH a
        rw [← h1 k, hF]; rfl
      rw [hF, hH]; rfl
    have cH : ∃ a b, H a ≠ H b := by
      by_contra hc
      push Not at hc
      obtain ⟨a, b, hab⟩ := cF
      obtain ⟨k, rfl⟩ := sF a
      obtain ⟨l, rfl⟩ := sF b
      exact hab (by rw [h1, h1]; exact hc _ _)
    -- rational values are renamed to integers
    let e : ℚ → ℤ := fun c => (Encodable.encode c : ℤ)
    have he : Function.Injective e := fun a b h =>
      Encodable.encode_injective (by simpa only [e, Nat.cast_inj] using h)
    refine ⟨p, q, fun z => e (F z), fun z => e (H z), hpq, ⟨hp, p1, ?_, fun z => by simp⟩,
      ⟨hq, q1, ?_, fun z => by simp⟩, fun k => by simp only [h1]⟩
    · obtain ⟨a, b, hab⟩ := cF
      obtain ⟨u, rfl⟩ := ZMod.intCast_surjective a
      obtain ⟨v, rfl⟩ := ZMod.intCast_surjective b
      exact ⟨u, v, fun h => hab (he h)⟩
    · obtain ⟨a, b, hab⟩ := cH
      obtain ⟨u, rfl⟩ := ZMod.intCast_surjective a
      obtain ⟨v, rfl⟩ := ZMod.intCast_surjective b
      exact ⟨u, v, fun h => hab (he h)⟩
  have P97 : Nat.Prime 97 := by norm_num
  have P89 : Nat.Prime 89 := by norm_num
  have P83 : Nat.Prime 83 := by norm_num
  by_cases a : ∃ r, ∀ k, x k % (97 : ℕ) ≠ r % (97 : ℕ) <;>
  by_cases b : ∃ r, ∀ k, x k % (89 : ℕ) ≠ r % (89 : ℕ)
  · exact empty 97 89 P97 P89 (by norm_num) (by norm_num) (by norm_num) a b
  · by_cases c : ∃ r, ∀ k, x k % (83 : ℕ) ≠ r % (83 : ℕ)
    · exact empty 97 83 P97 P83 (by norm_num) (by norm_num) (by norm_num) a c
    · push Not at b c
      exact full 89 83 P89 P83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b c
  · by_cases c : ∃ r, ∀ k, x k % (83 : ℕ) ≠ r % (83 : ℕ)
    · exact empty 89 83 P89 P83 (by norm_num) (by norm_num) (by norm_num) b c
    · push Not at a c
      exact full 97 83 P97 P83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) a c
  · push Not at a b
    exact full 97 89 P97 P89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) a b

/-- USA TST 2025 Problem 1. Ana writes down integers x 0, …, x (n - 1). She has a winning strategy
if there is a list x and a rule `decide` that turns the list of answers into a prime such that for
every secret (p, f) (p prime, p < 100, f nonconstant with f (x + p) = f x) the rule gives p.
The smallest such positive n is 171. -/
theorem tst2025_p1 :
    IsLeast {n : ℕ | 0 < n ∧ ∃ (x : Fin n → ℤ) (decide : (Fin n → ℤ) → ℕ),
      ∀ p f, Secret p f → decide (fun k => f (x k)) = p} 171 := by
  classical
  constructor
  · refine ⟨by norm_num, fun k => 97 * (k : ℕ), fun ans =>
      if h : ∃ p f, Secret p f ∧ (fun k : Fin 171 => f (97 * (k : ℕ))) = ans then h.choose else 0, ?_⟩
    intro p f hf
    have hex : ∃ q g, Secret q g ∧
        (fun k : Fin 171 => g (97 * (k : ℕ))) = fun k : Fin 171 => f (97 * (k : ℕ)) := ⟨p, f, hf, rfl⟩
    refine (dite_eq_left hex).trans ?_
    obtain ⟨g, hg, heq⟩ := hex.choose_spec
    generalize hex.choose = q at *
    have h : ∀ k : ℕ, k < 171 → g (97 * k) = f (97 * k) := fun k hk => congrFun heq ⟨k, hk⟩
    rcases lt_trichotomy q p with h1 | h1 | h1
    · exact (list_good q p g f hg hf h h1).elim
    · exact h1
    · exact (list_good p q f g hf hg (fun k hk => (h k hk).symm) h1).elim
  · rintro n ⟨-, x, decide, hdec⟩
    by_contra hlt
    obtain ⟨p, q, f, g, hpq, hf, hg, h⟩ := confusion n (by omega) x
    apply hpq
    rw [← hdec p f hf, ← hdec q g hg]
    congr 1
    exact funext h

#print axioms tst2025_p1
