import Mathlib

open Multiset

namespace Crowd

/-! Room sizes are kept as a multiset, so rooms have no names. -/

/-- One student walks from a room with a + 1 students to a different room with b ≥ a + 1 students. -/
def Mv (S T : Multiset ℕ) : Prop :=
  ∃ a b R, a + 1 ≤ b ∧ S = (a + 1) ::ₘ b ::ₘ R ∧ T = a ::ₘ (b + 1) ::ₘ R

/-- No two rooms are both nonempty. -/
def Term (S : Multiset ℕ) : Prop := ∀ a b R, S ≠ (a + 1) ::ₘ (b + 1) ::ₘ R

/-- `G n S`: some game of exactly n moves leads from S to a final position. -/
def G : ℕ → Multiset ℕ → Prop
  | 0, S => Term S
  | n + 1, S => ∃ T, Mv S T ∧ G n T

lemma Mv.sum {S T : Multiset ℕ} (h : Mv S T) : T.sum = S.sum := by
  obtain ⟨a, b, R, -, rfl, rfl⟩ := h
  simp only [sum_cons]; omega

lemma Mv.card {S T : Multiset ℕ} (h : Mv S T) : T.card = S.card := by
  obtain ⟨a, b, R, -, rfl, rfl⟩ := h
  simp

/-- Splitting two equally full rooms first is never a mistake. -/
lemma exchange (s : ℕ) : ∀ n R, G n ((s + 1) ::ₘ (s + 1) ::ₘ R) →
    ∃ m, n ≤ m + 1 ∧ G m (s ::ₘ (s + 2) ::ₘ R) := by
  intro n
  induction n with
  | zero => intro R h; exact absurd rfl (h s s R)
  | succ n ih =>
    rintro R ⟨T, ⟨a, b, R', hab, e1, rfl⟩, hG⟩
    rcases cons_eq_cons.mp e1 with ⟨h1, h2⟩ | ⟨h1, C, h2, h3⟩
    · obtain rfl : s = a := by omega
      rcases cons_eq_cons.mp h2 with ⟨rfl, rfl⟩ | ⟨h4, D, rfl, rfl⟩
      · exact ⟨n, le_rfl, hG⟩
      · refine ⟨n + 1, by omega, _, ⟨s + 1, b, s ::ₘ D, by omega, ?_, rfl⟩, ?_⟩
        · simp only [← singleton_add]; ac_rfl
        · convert hG using 1
          simp only [← singleton_add]; ac_rfl
    · rcases cons_eq_cons.mp h2 with ⟨h4, -⟩ | ⟨-, D, rfl, rfl⟩
      · exact absurd h4 h1
      · rcases cons_eq_cons.mp h3 with ⟨rfl, rfl⟩ | ⟨h5, E, rfl, h6⟩
        · refine ⟨n + 1, by omega, _, ⟨a, s, (s + 2) ::ₘ D, by omega, ?_, rfl⟩, ?_⟩
          · simp only [← singleton_add]; ac_rfl
          · convert hG using 1
            simp only [← singleton_add]; ac_rfl
        · rcases cons_eq_cons.mp h6 with ⟨h7, -⟩ | ⟨-, F, rfl, rfl⟩
          · exact absurd h7.symm h5
          · obtain ⟨m, hm, hGm⟩ := ih (a ::ₘ (b + 1) ::ₘ F) (by
              convert hG using 1
              simp only [← singleton_add]; ac_rfl)
            refine ⟨m + 1, by omega, _, ⟨a, b, s ::ₘ (s + 2) ::ₘ F, hab, ?_, rfl⟩, ?_⟩
            · simp only [← singleton_add]; ac_rfl
            · convert hGm using 1
              simp only [← singleton_add]; ac_rfl

/-! The second phase: the sum of all min(x, y) over pairs of rooms. Up to the constant total this is
twice the sum of rank times size. -/

def Psi (S : Multiset ℕ) : ℕ := (S.map fun x => (S.map fun y => min x y).sum).sum

lemma Psi_cons (a : ℕ) (R : Multiset ℕ) :
    Psi (a ::ₘ R) = a + 2 * (R.map fun y => min a y).sum + Psi R := by
  unfold Psi
  simp only [map_cons, sum_cons, min_self, sum_map_add]
  have : (R.map fun x => min x a).sum = (R.map fun y => min a y).sum := by
    simp only [min_comm]
  rw [this]; ring

lemma sum_le_Psi (S : Multiset ℕ) : S.sum ≤ Psi S := by
  induction S using Multiset.induction_on with
  | zero => simp
  | cons a R ih => rw [Psi_cons, sum_cons]; omega

lemma Psi_two (a b : ℕ) (R : Multiset ℕ) (h : a ≤ b) : Psi (a ::ₘ b ::ₘ R) =
    3 * a + b + 2 * (R.map fun y => min a y + min b y).sum + Psi R := by
  rw [Psi_cons, Psi_cons, map_cons, sum_cons, min_eq_left h, sum_map_add]; ring

lemma Psi_drop {S T : Multiset ℕ} (h : Mv S T) : Psi T + 2 ≤ Psi S := by
  obtain ⟨a, b, R, hab, rfl, rfl⟩ := h
  rw [Psi_two _ _ _ hab, Psi_two _ _ _ (by omega)]
  have : (R.map fun y => min a y + min (b + 1) y).sum ≤
      (R.map fun y => min (a + 1) y + min b y).sum :=
    sum_map_le_sum_map _ _ fun y _ => by omega
  omega

lemma Psi_exact (a b : ℕ) (R : Multiset ℕ) (hab : a + 1 ≤ b) (hR : ∀ c ∈ R, c ≤ a ∨ b + 1 ≤ c) :
    Psi (a ::ₘ (b + 1) ::ₘ R) + 2 = Psi ((a + 1) ::ₘ b ::ₘ R) := by
  rw [Psi_two _ _ _ hab, Psi_two _ _ _ (by omega)]
  have : (R.map fun y => min a y + min (b + 1) y) = (R.map fun y => min (a + 1) y + min b y) :=
    map_congr rfl fun y hy => by have := hR y hy; omega
  rw [this]; omega

lemma G_le_Psi : ∀ n S, G n S → 2 * n + S.sum ≤ Psi S := by
  intro n
  induction n with
  | zero => intro S _; simpa using sum_le_Psi S
  | succ n ih =>
    rintro S ⟨T, h, hG⟩
    have := ih T hG
    have := Psi_drop h
    rw [h.sum] at *
    omega

/-- Positions met while one student at a time walks from the smallest room to the largest:
at most one size is doubled, and then the size just below it is missing. -/
def Q (S : Multiset ℕ) : Prop :=
  (∀ v, count (v + 1) S ≤ 2) ∧ (∀ v, count (v + 2) S = 2 → count (v + 1) S = 0) ∧
  (∀ u v, count (u + 1) S = 2 → count (v + 1) S = 2 → u = v)

lemma walk_step (S : Multiset ℕ) (hQ : Q S) (hT : ¬ Term S) :
    ∃ T, Mv S T ∧ Q T ∧ Psi T + 2 = Psi S := by
  obtain ⟨q1, q2, q3⟩ := hQ
  by_cases hd : ∃ v, count (v + 1) S = 2
  · obtain ⟨v, hv⟩ := hd
    obtain ⟨S1, rfl⟩ := exists_cons_of_mem (count_pos.mp (by omega : 0 < count (v + 1) S))
    rw [count_cons_self] at hv
    obtain ⟨R, rfl⟩ := exists_cons_of_mem (count_pos.mp (by omega : 0 < count (v + 1) S1))
    rw [count_cons_self] at hv
    have hv0 : count (v + 1) R = 0 := by omega
    have oneR : ∀ u, count (u + 1) R ≤ 1 := by
      intro u
      by_contra h
      have a1 := q1 u
      have a4 : count (v + 1) ((v + 1) ::ₘ (v + 1) ::ₘ R) = 2 := by simp [hv0]
      have h1 : u ≠ v := by rintro rfl; omega
      have a5 : count (u + 1) ((v + 1) ::ₘ (v + 1) ::ₘ R) = count (u + 1) R := by
        simp [h1]
      exact h1 (q3 u v (by omega) a4)
    have below : ∀ u, u + 1 = v → count (u + 1) R = 0 := by
      rintro u rfl
      have a4 : count (u + 2) ((u + 1 + 1) ::ₘ (u + 1 + 1) ::ₘ R) = 2 := by simp [hv0]
      have := q2 u a4
      simpa using this
    have key : ∀ u, count (u + 1) (v ::ₘ (v + 1 + 1) ::ₘ R) = 2 → u = v + 1 := by
      intro u hu
      have a1 := oneR u
      have a2 := below u
      simp only [count_cons] at hu
      split_ifs at hu <;> omega
    refine ⟨_, ⟨v, v + 1, R, le_rfl, rfl, rfl⟩, ⟨?_, ?_, ?_⟩, Psi_exact _ _ _ le_rfl ?_⟩
    · intro u
      have a1 := oneR u
      simp only [count_cons]
      split_ifs <;> omega
    · intro u hu
      obtain rfl : u = v := by have := key (u + 1) hu; omega
      simp [hv0]
    · intro u w h1 h2
      rw [key u h1, key w h2]
    · intro c hc
      have : c ≠ v + 1 := by
        rintro rfl
        exact absurd hv0 (count_pos.mpr hc).ne'
      omega
  · push Not at hd
    have one : ∀ v, count (v + 1) S ≤ 1 := fun v => by have := q1 v; have := hd v; omega
    -- the two smallest nonempty rooms
    unfold Term at hT
    push Not at hT
    obtain ⟨x, y, R0, hS⟩ := hT
    have hx : x + 1 ∈ S := by rw [hS]; simp
    have hy : y + 1 ∈ S := by rw [hS]; simp
    have hxy : x ≠ y := by
      rintro rfl
      have := one x
      rw [hS] at this; simp at this
    have ex : ∃ a, a + 1 ∈ S := ⟨x, hx⟩
    classical
    obtain ⟨a, ha1, ha2⟩ : ∃ a, a + 1 ∈ S ∧ ∀ c, c + 1 ∈ S → a ≤ c :=
      ⟨Nat.find ex, Nat.find_spec ex, fun c hc => Nat.find_min' ex hc⟩
    have eb : ∃ b, a + 1 < b ∧ b ∈ S := by
      have h1 := ha2 x hx
      have h2 := ha2 y hy
      by_cases h : a = x
      · exact ⟨y + 1, by omega, hy⟩
      · exact ⟨x + 1, by omega, hx⟩
    obtain ⟨b, ⟨hb0, hb1⟩, hb2⟩ : ∃ b, (a + 1 < b ∧ b ∈ S) ∧ ∀ c, a + 1 < c → c ∈ S → b ≤ c :=
      ⟨Nat.find eb, Nat.find_spec eb, fun c h hc => Nat.find_min' eb ⟨h, hc⟩⟩
    obtain ⟨S1, rfl⟩ := exists_cons_of_mem ha1
    rw [mem_cons] at hb1
    obtain ⟨R, rfl⟩ := exists_cons_of_mem (hb1.resolve_left (by omega))
    have cb : count b R = 0 := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have := one b'
      rw [count_cons, count_cons_self] at this; omega
    have ca : count (a + 1) R = 0 := by
      have := one a
      rw [count_cons_self, count_cons] at this; omega
    have low : ∀ c, c < a → count (c + 1) R = 0 := by
      intro c hc
      rw [count_eq_zero]
      intro h
      have := ha2 c (by simp [h])
      omega
    have oneR : ∀ v, count (v + 1) R ≤ 1 := by
      intro v
      have := one v
      rw [count_cons, count_cons] at this; omega
    refine ⟨_, ⟨a, b, R, hb0.le, rfl, rfl⟩, ⟨?_, ?_, ?_⟩, Psi_exact _ _ _ hb0.le ?_⟩
    · intro u
      have a1 := oneR u
      simp only [count_cons]
      split_ifs <;> omega
    · intro u hu
      have a1 : count (u + 2) R ≤ 1 := oneR (u + 1)
      have a2 : u + 1 < a → count (u + 2) R = 0 := low (u + 1)
      simp only [count_cons] at hu ⊢
      have : u + 1 = b := by
        split_ifs at hu <;> omega
      subst this
      rw [cb]
      split_ifs <;> omega
    · have key : ∀ u, count (u + 1) (a ::ₘ (b + 1) ::ₘ R) = 2 → u = b := by
        intro u hu
        have a1 := oneR u
        have a2 := low u
        simp only [count_cons] at hu
        split_ifs at hu <;> omega
      intro u w h1 h2
      rw [key u h1, key w h2]
    · intro c hc
      have h1 : c ≠ a + 1 := by rintro rfl; exact absurd ca (count_pos.mpr hc).ne'
      have h2 : c ≠ b := by rintro rfl; exact absurd cb (count_pos.mpr hc).ne'
      rcases c with _ | c
      · exact Or.inl (Nat.zero_le _)
      · have h3 := ha2 c (by simp [hc])
        have h4 := hb2 (c + 1) (by omega) (by simp [hc])
        omega

lemma Psi_term (S : Multiset ℕ) (h : Term S) : Psi S = S.sum := by
  induction S using Multiset.induction_on with
  | zero => simp [Psi]
  | cons a R ih =>
    have hR : Term R := by
      intro x y R' e
      exact h x y (a ::ₘ R') (by rw [e]; simp only [← singleton_add]; ac_rfl)
    rw [Psi_cons, sum_cons, ih hR]
    have : (R.map fun y => min a y).sum = 0 := by
      rw [sum_eq_zero_iff]
      intro m hm
      rw [mem_map] at hm
      obtain ⟨y, hy, rfl⟩ := hm
      rcases a with _ | a
      · simp
      rcases y with _ | y
      · simp
      obtain ⟨R', rfl⟩ := exists_cons_of_mem hy
      exact absurd rfl (h a y R')
    rw [this]; ring

/-- From such a position there is a game in which every move lowers `Psi` by exactly 2. -/
lemma walk_game : ∀ c S, Psi S = c → Q S → ∃ n, G n S ∧ Psi S = S.sum + 2 * n := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro S hc hQ
    by_cases hT : Term S
    · exact ⟨0, hT, by simpa using Psi_term S hT⟩
    · obtain ⟨T, h1, h2, h3⟩ := walk_step S hQ hT
      obtain ⟨n, h4, h5⟩ := ih (Psi T) (by omega) T rfl h2
      refine ⟨n + 1, ⟨T, h1, h4⟩, ?_⟩
      rw [h1.sum] at h5; omega

/-! The first phase: splits. -/

def sq (S : Multiset ℕ) : ℕ := (S.map fun x => x ^ 2).sum

lemma sq_cons (a : ℕ) (R : Multiset ℕ) : sq (a ::ₘ R) = a ^ 2 + sq R := by simp [sq]

/-- Between any two empty spots inside the occupied range there is a doubled spot. -/
def Inv (S : Multiset ℕ) : Prop :=
  ∀ g h, g < h → count g S = 0 → count h S = 0 → (∃ x, x < g ∧ 0 < count x S) →
    (∃ y, h < y ∧ 0 < count y S) → ∃ v, g < v ∧ v < h ∧ 2 ≤ count v S

lemma inv_split (s : ℕ) (R : Multiset ℕ) (hI : Inv ((s + 1) ::ₘ (s + 1) ::ₘ R)) :
    Inv (s ::ₘ (s + 2) ::ₘ R) := by
  set S := (s + 1) ::ₘ (s + 1) ::ₘ R with hS
  set T := s ::ₘ (s + 2) ::ₘ R with hT
  have c0 : ∀ x, x ≠ s → x ≠ s + 1 → x ≠ s + 2 → count x T = count x S := by
    intro x h1 h2 h3; simp [hS, hT, h1, h2, h3]
  have c1 : count s T = count s S + 1 := by simp [hS, hT]
  have c2 : count (s + 2) T = count (s + 2) S + 1 := by simp [hS, hT]
  have c3 : 2 ≤ count (s + 1) S := by simp [hS]
  have mono : ∀ x, x ≠ s + 1 → count x S ≤ count x T := by
    intro x hx
    by_cases h1 : x = s
    · subst h1; omega
    by_cases h2 : x = s + 2
    · subst h2; omega
    exact (c0 x h1 hx h2).ge
  clear_value S T
  intro g h hgh hg hh ⟨x, hx, hxT⟩ ⟨y, hy, hyT⟩
  have hgs : g ≠ s := by rintro rfl; omega
  have hgs2 : g ≠ s + 2 := by rintro rfl; omega
  have hhs : h ≠ s := by rintro rfl; omega
  have hhs2 : h ≠ s + 2 := by rintro rfl; omega
  by_cases e1 : g = s + 1
  · subst e1
    have hh' : count h S = 0 := by rw [← c0 h hhs (by omega) hhs2]; exact hh
    by_cases e2 : count (s + 2) S = 0
    · obtain ⟨v, v1, v2, v3⟩ := hI (s + 2) h (by omega) e2 hh' ⟨s + 1, by omega, by omega⟩
        ⟨y, hy, by rw [← c0 y (by omega) (by omega) (by omega)]; exact hyT⟩
      exact ⟨v, by omega, v2, v3.trans (mono v (by omega))⟩
    · exact ⟨s + 2, by omega, by omega, by omega⟩
  by_cases e3 : h = s + 1
  · subst e3
    have hg' : count g S = 0 := by rw [← c0 g hgs (by omega) hgs2]; exact hg
    by_cases e2 : count s S = 0
    · obtain ⟨v, v1, v2, v3⟩ := hI g s (by omega) hg' e2
        ⟨x, hx, by rw [← c0 x (by omega) (by omega) (by omega)]; exact hxT⟩
        ⟨s + 1, by omega, by omega⟩
      exact ⟨v, v1, by omega, v3.trans (mono v (by omega))⟩
    · exact ⟨s, by omega, by omega, by omega⟩
  have hg' : count g S = 0 := by rw [← c0 g hgs e1 hgs2]; exact hg
  have hh' : count h S = 0 := by rw [← c0 h hhs e3 hhs2]; exact hh
  have lowS : ∃ x, x < g ∧ 0 < count x S := by
    by_cases a1 : x = s
    · exact ⟨s + 1, by omega, by omega⟩
    by_cases a2 : x = s + 1
    · exact ⟨s + 1, by omega, by omega⟩
    by_cases a3 : x = s + 2
    · exact ⟨s + 1, by omega, by omega⟩
    exact ⟨x, hx, by rw [← c0 x a1 a2 a3]; exact hxT⟩
  have highS : ∃ y, h < y ∧ 0 < count y S := by
    by_cases a1 : y = s
    · exact ⟨s + 1, by omega, by omega⟩
    by_cases a2 : y = s + 1
    · exact ⟨s + 1, by omega, by omega⟩
    by_cases a3 : y = s + 2
    · exact ⟨s + 1, by omega, by omega⟩
    exact ⟨y, hy, by rw [← c0 y a1 a2 a3]; exact hyT⟩
  obtain ⟨v, v1, v2, v3⟩ := hI g h hgh hg' hh' lowS highS
  by_cases e4 : v = s + 1
  · subst e4
    by_cases e2 : count s S = 0
    · obtain ⟨w, w1, w2, w3⟩ := hI g s (by omega) hg' e2 lowS ⟨s + 1, by omega, by omega⟩
      exact ⟨w, w1, by omega, w3.trans (mono w (by omega))⟩
    · exact ⟨s, by omega, by omega, by omega⟩
  · exact ⟨v, v1, v2, v3.trans (mono v e4)⟩

/-- The turning point: sizes 1, …, 63 without 6, and 38 empty rooms. -/
def D : Multiset ℕ := ((Finset.Icc 1 63).erase 6).val + replicate 38 0

/-- n different positive numbers have sum at least 1 + 2 + … + n. -/
lemma sum_distinct : ∀ n (P : Finset ℕ), P.card = n → (∀ x ∈ P, 0 < x) →
    n * (n + 1) ≤ 2 * ∑ x ∈ P, x := by
  intro n
  induction n with
  | zero => intro P _ _; simp
  | succ n ih =>
    intro P hP hpos
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := ih (P.erase (P.max' hne)) (by
      rw [Finset.card_erase_of_mem (P.max'_mem _), hP]; rfl)
      (fun x hx => hpos x (Finset.mem_of_mem_erase hx))
    have h2 : n + 1 ≤ P.max' hne := by
      have : P ⊆ Finset.Icc 1 (P.max' hne) := fun x hx =>
        Finset.mem_Icc.mpr ⟨hpos x hx, P.le_max' x hx⟩
      have := Finset.card_le_card this
      rw [hP, Nat.card_Icc] at this
      omega
    rw [← Finset.sum_erase_add _ _ (P.max'_mem hne)]
    nlinarith

lemma turning (S : Multiset ℕ) (hc : S.card = 100) (hs : S.sum = 2010) (hI : Inv S)
    (hd : ∀ v, count (v + 1) S ≤ 1) : S = D := by
  classical
  -- P is the set of positive sizes
  set P : Finset ℕ := S.toFinset.erase 0 with hP
  have memP : ∀ x, x ∈ P ↔ x ≠ 0 ∧ x ∈ S := by intro x; simp [hP]
  have hSP : S = P.val + replicate (count 0 S) 0 := by
    ext x
    rw [count_add, count_replicate]
    rcases x with _ | x
    · have : count 0 P.val = 0 := by
        rw [count_eq_zero]; intro h; exact ((memP 0).mp h).1 rfl
      simp [this]
    · have h1 := hd x
      by_cases h : x + 1 ∈ S
      · have h2 : count (x + 1) P.val = 1 :=
          count_eq_one_of_mem P.nodup ((memP _).mpr ⟨by omega, h⟩)
        have h3 := count_pos.mpr h
        simp [h2]; omega
      · have h2 : count (x + 1) P.val = 0 := by
          rw [count_eq_zero]; intro h'; exact h ((memP _).mp h').2
        rw [h2, count_eq_zero.mpr h]; simp
  clear hP
  clear_value P
  have hsum : ∑ x ∈ P, x = 2010 := by
    rw [hSP] at hs
    simpa using hs
  have hcard : P.card + count 0 S = 100 := by
    rw [← hc]; conv_rhs => rw [hSP]
    simp
  have hPne : P.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]; intro h; rw [h] at hsum; simp at hsum
  obtain ⟨K, hK, hKmax⟩ : ∃ K ∈ P, ∀ x ∈ P, x ≤ K := ⟨P.max' hPne, P.max'_mem _, P.le_max'⟩
  -- 100 different positive sizes would be too many students, so some room is empty
  have h0 : 0 < count 0 S := by
    by_contra h
    have h1 : P.card = 100 := by omega
    have h2 := sum_distinct 100 P h1 (fun x hx => Nat.pos_of_ne_zero ((memP x).mp hx).1)
    omega
  have hgap : ∀ g h, 0 < g → g < h → h < K → g ∉ P → h ∉ P → False := by
    intro g h a1 a2 a3 a4 a5
    have nin : ∀ x, 0 < x → x ∉ P → count x S = 0 := fun x hx hxP => by
      rw [count_eq_zero]; intro h; exact hxP ((memP x).mpr ⟨by omega, h⟩)
    obtain ⟨v, v1, v2, v3⟩ := hI g h a2 (nin g a1 a4) (nin h (by omega) a5) ⟨0, a1, h0⟩
      ⟨K, a3, count_pos.mpr ((memP K).mp hK).2⟩
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have := hd w
    omega
  have hsub : P ⊆ Finset.Icc 1 K := fun x hx => by
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr ((memP x).mp hx).1, hKmax x hx⟩
  have hgauss : 2 * ∑ x ∈ Finset.Icc 1 K, x = K * (K + 1) := by
    have := Finset.sum_range_id_mul_two (K + 1)
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at this
    have e : Finset.Ico (0 + 1) (K + 1) = Finset.Icc 1 K := by ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [e, Nat.add_sub_cancel] at this
    linarith
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr ((memP K).mp hK).1
  have fin : ∃ h, h < K ∧ P = (Finset.Icc 1 K).erase h := by
    by_cases hall : Finset.Icc 1 K ⊆ P
    · refine ⟨0, by omega, ?_⟩
      rw [Finset.erase_eq_of_notMem (by simp)]
      exact hsub.antisymm hall
    · rw [Finset.not_subset] at hall
      obtain ⟨h, h1, h2⟩ := hall
      rw [Finset.mem_Icc] at h1
      have h3 : h ≠ K := by rintro rfl; exact h2 hK
      refine ⟨h, by omega, ?_⟩
      ext x
      rw [Finset.mem_erase, Finset.mem_Icc]
      constructor
      · intro hx
        exact ⟨by rintro rfl; exact h2 hx, Finset.mem_Icc.mp (hsub hx)⟩
      · rintro ⟨x1, x2, x3⟩
        by_contra hxP
        have : x ≠ K := by rintro rfl; exact hxP hK
        rcases lt_or_gt_of_ne x1 with h' | h'
        · exact hgap x h (by omega) h' (by omega) hxP h2
        · exact hgap h x (by omega) h' (by omega) h2 hxP
  obtain ⟨h, hhK, hPe⟩ := fin
  have tot : ∑ x ∈ Finset.Icc 1 K, x = 2010 + h := by
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · rw [Finset.erase_eq_of_notMem (by simp)] at hPe
      rw [← hPe, hsum]
    · rw [← Finset.sum_erase_add _ _ (Finset.mem_Icc.mpr ⟨hpos, hhK.le⟩), ← hPe, hsum]
  have hK63 : K = 63 := by
    have l1 : 63 ≤ K := by by_contra hlt; have : K ≤ 62 := by omega
                           nlinarith
    have l2 : K ≤ 63 := by by_contra hlt; have : 64 ≤ K := by omega
                           nlinarith
    omega
  subst hK63
  have hh : h = 6 := by omega
  subst hh
  have hz : count 0 S = 38 := by
    have : P.card = 62 := by rw [hPe]; decide
    omega
  rw [hSP, hz, hPe]; rfl

lemma sq_D : sq D = 85308 := by decide +kernel
lemma Psi_D : Psi D = 84624 := by decide +kernel
lemma sum_D : D.sum = 2010 := by decide +kernel
lemma Q_D : Q D := by
  have h : ∀ v, count (v + 1) D ≤ 1 := by
    intro v
    rw [D, count_add, count_replicate]
    have := Multiset.nodup_iff_count_le_one.mp ((Finset.Icc 1 63).erase 6).nodup (v + 1)
    simpa using this
  refine ⟨fun v => (h v).trans (by norm_num), fun v hv => ?_, fun u v hu => ?_⟩
  · have : count (v + 2) D ≤ 1 := h (v + 1)
    omega
  · have := h u; omega

/-- The exact length of the longest game, for all positions of the first phase. -/
lemma phase_one : ∀ c S, Psi S = c → S.card = 100 → S.sum = 2010 → Inv S →
    ∃ b, G b S ∧ (∀ n, G n S → n ≤ b) ∧ 2 * b + sq S = 167922 := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro S hc h1 h2 h3
    by_cases hd : ∀ v, count (v + 1) S ≤ 1
    · rw [turning S h1 h2 h3 hd]
      obtain ⟨n, hn, hn2⟩ := walk_game _ D rfl Q_D
      rw [Psi_D, sum_D] at hn2
      refine ⟨n, hn, fun m hm => ?_, by rw [sq_D]; omega⟩
      have := G_le_Psi m D hm
      rw [Psi_D, sum_D] at this
      omega
    · push Not at hd
      obtain ⟨s, hs⟩ := hd
      obtain ⟨S1, rfl⟩ := exists_cons_of_mem (count_pos.mp (by omega : 0 < count (s + 1) S))
      rw [count_cons_self] at hs
      obtain ⟨R, rfl⟩ := exists_cons_of_mem (count_pos.mp (by omega : 0 < count (s + 1) S1))
      have hm : Mv ((s + 1) ::ₘ (s + 1) ::ₘ R) (s ::ₘ (s + 2) ::ₘ R) :=
        ⟨s, s + 1, R, le_rfl, rfl, rfl⟩
      have hp := Psi_drop hm
      obtain ⟨b, b1, b2, b3⟩ := ih _ (by omega) _ rfl (hm.card.trans h1) (hm.sum.trans h2)
        (inv_split s R h3)
      refine ⟨b + 1, ⟨_, hm, b1⟩, fun n hn => ?_, ?_⟩
      · obtain ⟨m, m1, m2⟩ := exchange s n R hn
        have := b2 m m2
        omega
      · simp only [sq_cons] at b3 ⊢
        nlinarith

/-- The level start: 90 rooms of 20 and 10 rooms of 21. -/
def B : Multiset ℕ := replicate 90 20 + replicate 10 21

lemma count_B (x : ℕ) : count x B = (if x = 20 then 90 else 0) + (if x = 21 then 10 else 0) := by
  simp only [B, count_add, count_replicate, eq_comm]

lemma level : G 63756 B ∧ ∀ n, G n B → n ≤ 63756 := by
  have hI : Inv B := by
    rintro g h hgh hg hh ⟨x, hx, hx2⟩ ⟨y, hy, hy2⟩
    rw [count_B] at hg hh hx2 hy2
    split_ifs at hg hh hx2 hy2 <;> omega
  obtain ⟨b, b1, b2, b3⟩ := phase_one _ B rfl (by decide +kernel) (by decide +kernel) hI
  have : sq B = 40410 := by decide +kernel
  obtain rfl : b = 63756 := by omega
  exact ⟨b1, b2⟩

/-- Every game can be extended backwards to the level start. -/
lemma upper : ∀ c S, sq S = c → S.card = 100 → S.sum = 2010 → ∀ n, G n S → n ≤ 63756 := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro S hc h1 h2 n hn
    by_cases hd : ∃ y ∈ S, ∃ x ∈ S, y + 2 ≤ x
    · obtain ⟨y, hy, x, hx, hxy⟩ := hd
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
      obtain ⟨S1, rfl⟩ := exists_cons_of_mem hy
      rw [mem_cons] at hx
      obtain ⟨R, rfl⟩ := exists_cons_of_mem (hx.resolve_left (by omega))
      have hm : Mv ((y + 1) ::ₘ (y + 1 + k) ::ₘ R) (y ::ₘ (y + 2 + k) ::ₘ R) :=
        ⟨y, y + 1 + k, R, by omega, rfl, by rw [show y + 2 + k = y + 1 + k + 1 by ring]⟩
      have := ih _ (by
        rw [← hc]; simp only [sq_cons]; nlinarith) _ rfl
        (hm.card.symm.trans h1) (hm.sum.symm.trans h2) (n + 1) ⟨_, hm, hn⟩
      omega
    · push Not at hd
      have hne : ∃ m, m ∈ S := card_pos_iff_exists_mem.mp (by omega)
      classical
      set m := Nat.find hne with hm
      have m1 : m ∈ S := Nat.find_spec hne
      have m2 : ∀ x ∈ S, m ≤ x := fun x hx => Nat.find_min' hne hx
      clear_value m
      have hS : S = replicate (count m S) m + replicate (count (m + 1) S) (m + 1) := by
        ext x
        rw [count_add, count_replicate, count_replicate]
        by_cases hx : x ∈ S
        · have := m2 x hx
          have := hd m m1 x hx
          have : x = m ∨ x = m + 1 := by omega
          rcases this with rfl | rfl <;> simp
        · have a1 : m ≠ x := by rintro rfl; exact hx m1
          rw [count_eq_zero.mpr hx]
          by_cases a2 : m + 1 = x
          · subst a2; simp [count_eq_zero.mpr hx]
          · simp [a1, a2]
      have p1 := count_pos.mpr m1
      generalize count m S = p at *
      generalize count (m + 1) S = q at *
      subst hS
      simp at h1 h2
      have hm20 : m = 20 := by nlinarith
      subst hm20
      obtain ⟨rfl, rfl⟩ : p = 90 ∧ q = 10 := by omega
      exact level.2 n hn

/-! The students. A position `p : α → β` tells in which room (in β) each student (in α) is. -/

section students

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The number of students in room r. -/
def occ (p : α → β) (r : β) : ℕ := (Finset.univ.filter fun a => p a = r).card

/-- Everyone is in the same classroom. -/
def Together (p : α → β) : Prop := ∃ r, ∀ a, p a = r

/-- One student `a` walks from the room `p a` into a different room `r` that has at least as many
students as `p a` before the move. -/
def Step (p q : α → β) : Prop :=
  ∃ a r, r ≠ p a ∧ occ p (p a) ≤ occ p r ∧ q = Function.update p a r

def sizes (p : α → β) : Multiset ℕ := (Finset.univ : Finset (β)).val.map (occ p)

lemma sizes_card (p : α → β) : (sizes p).card = Fintype.card β := by
  unfold sizes; rw [card_map]; rfl

lemma sizes_sum (p : α → β) : (sizes p).sum = Fintype.card α := by
  have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (α)))
    (t := (Finset.univ : Finset (β))) (f := p) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.card_univ] at this
  exact this.symm

lemma occ_update (p : α → β) (a : α) (r : β) (hr : r ≠ p a) :
    (occ p (p a) = occ (Function.update p a r) (p a) + 1) ∧
    (occ (Function.update p a r) r = occ p r + 1) ∧
    ∀ k, k ≠ p a → k ≠ r → occ (Function.update p a r) k = occ p k := by
  refine ⟨?_, ?_, ?_⟩
  · unfold occ
    rw [← Finset.card_insert_of_notMem (a := a)
      (s := Finset.univ.filter fun b => Function.update p a r b = p a) (by simp [hr])]
    congr 1; ext b
    by_cases h : b = a
    · subst h; simp
    · simp [h]
  · unfold occ
    rw [← Finset.card_insert_of_notMem (a := a)
      (s := Finset.univ.filter fun b => p b = r) (by simp [hr.symm])]
    congr 1; ext b
    by_cases h : b = a
    · subst h; simp
    · simp [h]
  · intro k h1 h2
    unfold occ
    congr 1; ext b
    by_cases h : b = a
    · subst h; simp [h1.symm, h2.symm]
    · simp [h]

lemma sizes_eq (p : α → β) (i j : β) (hij : i ≠ j) :
    sizes p = occ p i ::ₘ occ p j ::ₘ ((Finset.univ.val.erase i).erase j).map (occ p) := by
  have h1 : (Finset.univ : Finset (β)).val = i ::ₘ Finset.univ.val.erase i :=
    (cons_erase (Finset.mem_univ i)).symm
  have h2 : (Finset.univ : Finset (β)).val.erase i
      = j ::ₘ (Finset.univ.val.erase i).erase j :=
    (cons_erase ((mem_erase_of_ne hij.symm).mpr (Finset.mem_univ j))).symm
  unfold sizes
  conv_lhs => rw [h1, h2]
  simp only [map_cons]

lemma step_sizes (p : α → β) (a : α) (r : β) (hr : r ≠ p a) :
    ∃ R, sizes p = occ p (p a) ::ₘ occ p r ::ₘ R ∧
      sizes (Function.update p a r) = (occ p (p a) - 1) ::ₘ (occ p r + 1) ::ₘ R := by
  obtain ⟨h1, h2, h3⟩ := occ_update p a r hr
  refine ⟨_, sizes_eq p (p a) r hr.symm, ?_⟩
  rw [sizes_eq _ (p a) r hr.symm, h2, h1, Nat.add_sub_cancel]
  congr 2
  refine map_congr rfl fun k hk => ?_
  have nd : (Finset.univ : Finset (β)).val.Nodup := Finset.univ.nodup
  have k1 := (nd.erase (p a)).mem_erase_iff.mp hk
  have k2 := nd.mem_erase_iff.mp k1.2
  exact h3 k k2.1 k1.1

lemma step_mv {p q : α → β} (h : Step p q) : Mv (sizes p) (sizes q) := by
  obtain ⟨a, r, hr, hle, rfl⟩ := h
  obtain ⟨R, h1, h2⟩ := step_sizes p a r hr
  have := (occ_update p a r hr).1
  refine ⟨occ p (p a) - 1, occ p r, R, by omega, ?_, h2⟩
  rw [h1, Nat.sub_add_cancel (by omega)]

lemma mv_step {p : α → β} {T : Multiset ℕ} (h : Mv (sizes p) T) :
    ∃ q, Step p q ∧ sizes q = T := by
  obtain ⟨a, b, R, hab, h1, rfl⟩ := h
  obtain ⟨i, -, hi, h2⟩ := (map_eq_cons _ _ _ _).mpr h1
  obtain ⟨j, hj, hj1, h3⟩ := (map_eq_cons _ _ _ _).mpr h2
  have hij : j ≠ i := ((Finset.univ.nodup).mem_erase_iff.mp hj).1
  have : 0 < occ p i := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp this
  rw [Finset.mem_filter] at hx
  obtain ⟨-, rfl⟩ := hx
  refine ⟨_, ⟨x, j, hij, by omega, rfl⟩, ?_⟩
  obtain ⟨R', r1, r2⟩ := step_sizes p x j hij
  rw [r2, hi, hj1, Nat.add_sub_cancel]
  rw [r1, hi, hj1] at h1
  rw [(cons_inj_right _).mp ((cons_inj_right _).mp h1)]

lemma together_iff [Nonempty α] (p : α → β) : Together p ↔ Term (sizes p) := by
  constructor
  · rintro ⟨r, hr⟩ a b R h
    have h1 := sizes_sum p
    have zero : ∀ k, k ≠ r → occ p k = 0 := by
      intro k hk
      unfold occ
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      exact hk (hx.symm.trans (hr x))
    obtain ⟨i, -, hi, h2⟩ := (map_eq_cons _ _ _ _).mpr h
    obtain ⟨j, hj, hj1, h3⟩ := (map_eq_cons _ _ _ _).mpr h2
    have hij : j ≠ i := ((Finset.univ.nodup).mem_erase_iff.mp hj).1
    by_cases hir : i = r
    · have := zero j (fun h => hij (h.trans hir.symm)); omega
    · have := zero i hir; omega
  · intro h
    obtain ⟨z⟩ := ‹Nonempty α›
    refine ⟨p z, fun a => ?_⟩
    by_contra hne
    have pos : ∀ x, 0 < occ p (p x) := fun x =>
      Finset.card_pos.mpr ⟨x, by simp⟩
    have h1 := pos a
    have h2 := pos z
    apply h (occ p (p a) - 1) (occ p (p z) - 1)
      (((Finset.univ.val.erase (p a)).erase (p z)).map (occ p))
    rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
    exact sizes_eq p _ _ hne

lemma run_G [Nonempty α] : ∀ (M : ℕ) (p : ℕ → α → β), (∀ t < M, Step (p t) (p (t + 1))) →
    Together (p M) → G M (sizes (p 0)) := by
  intro M
  induction M with
  | zero => intro p _ h; exact (together_iff _).mp h
  | succ M ih =>
    intro p h1 h2
    exact ⟨_, step_mv (h1 0 (by omega)),
      ih (fun t => p (t + 1)) (fun t ht => h1 (t + 1) (by omega)) h2⟩

lemma G_run [Nonempty α] : ∀ (M : ℕ) (p0 : α → β), G M (sizes p0) →
    ∃ p : ℕ → α → β, p 0 = p0 ∧ (∀ t < M, Step (p t) (p (t + 1))) ∧ Together (p M) := by
  intro M
  induction M with
  | zero => intro p0 h; exact ⟨fun _ => p0, rfl, by omega, (together_iff _).mpr h⟩
  | succ M ih =>
    rintro p0 ⟨T, h1, h2⟩
    obtain ⟨q, hq, rfl⟩ := mv_step h1
    obtain ⟨p, a1, a2, a3⟩ := ih q h2
    refine ⟨fun t => Nat.casesOn t p0 p, rfl, ?_, a3⟩
    intro t ht
    rcases t with _ | t
    · simpa [a1] using hq
    · exact a2 t (by omega)

lemma step_not_together [Nonempty α] {p q : α → β} (h : Step p q) : ¬ Together p := by
  rw [together_iff]
  intro hT
  obtain ⟨a, b, R, hab, h1, -⟩ := step_mv h
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  exact hT a b R h1

end students

/-- Students 0–1799 fill rooms 0–89 by twenties, the others fill rooms 90–99 by twenty-ones. -/
def start (a : Fin 2010) : Fin 100 :=
  if h : (a : ℕ) < 1800 then ⟨(a : ℕ) / 20, by omega⟩ else ⟨90 + ((a : ℕ) - 1800) / 21, by omega⟩

lemma card_interval {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (l u : ℕ) (hu : u ≤ N)
    (h : ∀ a, P a ↔ l ≤ (a : ℕ) ∧ (a : ℕ) < u) : (Finset.univ.filter P).card = u - l := by
  rw [← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, h,
    Fin.valEmbedding_apply, Finset.mem_Ico]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩

lemma start_sizes : sizes start = B := by
  have h : ∀ r : Fin 100, occ start r = if (r : ℕ) < 90 then 20 else 21 := by
    intro r
    unfold occ
    have e : ∀ l u : ℕ, u ≤ 2010 → (∀ a : Fin 2010, start a = r ↔ l ≤ (a : ℕ) ∧ (a : ℕ) < u) →
        (Finset.univ.filter fun a => start a = r).card = u - l :=
      fun l u hu h => card_interval _ l u hu h
    have hr := r.2
    split_ifs with h9
    · rw [e (20 * r) (20 * r + 20) (by omega)]
      · omega
      · intro a
        unfold start
        rw [Fin.ext_iff]
        split_ifs <;> simp only [] <;> omega
    · rw [e (1800 + 21 * (r - 90)) (1800 + 21 * (r - 90) + 21) (by omega)]
      · omega
      · intro a
        unfold start
        rw [Fin.ext_iff]
        split_ifs <;> simp only [] <;> omega
  unfold sizes
  rw [show occ start = fun r : Fin 100 => if (r : ℕ) < 90 then 20 else 21 from funext h]
  decide +kernel

/-- No play goes on forever: after at most `Psi` / 2 minutes nobody can move. -/
theorem no_infinite_run : ¬ ∃ p : ℕ → Fin 2010 → Fin 100, ∀ t, Step (p t) (p (t + 1)) := by
  intro ⟨p, hp⟩
  have : ∀ t, Psi (sizes (p t)) + 2 * t ≤ Psi (sizes (p 0)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => have := Psi_drop (step_mv (hp t)); omega
  have := this (Psi (sizes (p 0)) + 1)
  omega

end Crowd

open Crowd in
/-- USA TST 2012 Problem 4. A position `p` tells in which of the 100 rooms each of the 2010
students is. In each minute t < M not everyone is in the same room, and one student walks into a
different room that has at least as many students as the room the student leaves (counted before
the move, see `Crowd.Step`). After M minutes everyone is in the same room (`Crowd.Together`) and
the process ends. The starting position is free. The maximum value of M is 63756.
(`Crowd.no_infinite_run` shows that the process cannot go on forever.) -/
theorem tst2012_p4 :
    IsGreatest {M : ℕ | ∃ p : ℕ → Fin 2010 → Fin 100,
      (∀ t < M, ¬ Together (p t) ∧ Step (p t) (p (t + 1))) ∧ Together (p M)} 63756 := by
  constructor
  · obtain ⟨p, -, h1, h2⟩ := G_run 63756 start (by rw [start_sizes]; exact level.1)
    exact ⟨p, fun t ht => ⟨step_not_together (h1 t ht), h1 t ht⟩, h2⟩
  · intro M hM
    obtain ⟨p, h1, h2⟩ := hM
    exact upper _ _ rfl ((sizes_card _).trans (Fintype.card_fin _))
      ((sizes_sum _).trans (Fintype.card_fin _)) M (run_G M p (fun t ht => (h1 t ht).2) h2)

#print axioms tst2012_p4
