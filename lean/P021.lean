import Mathlib

open Finset

section
variable {V : Type*} [DecidableEq V] (beat : V → V → Prop)

/-- A cycle c 0, …, c (k-1) of k different players of s, each beating the next. -/
def Cyc (s : Finset V) (k : ℕ) (c : ℕ → V) : Prop :=
  (∀ i < k, ∀ j < k, c i = c j → i = j) ∧ (∀ i < k, c i ∈ s) ∧
    (∀ i, i + 1 < k → beat (c i) (c (i + 1))) ∧ beat (c (k - 1)) (c 0)

/-- No clean cut: s is not the union of two nonempty parts with the upper beating the lower. -/
def NoCut (s : Finset V) : Prop :=
  ∀ U ⊆ s, U.Nonempty → (s \ U).Nonempty → ∃ u ∈ U, ∃ d ∈ s \ U, ¬ beat u d

/-- Insert a player w after place i of a cycle. -/
lemma Cyc.insert {s : Finset V} {k : ℕ} {c : ℕ → V} (h : Cyc beat s k c) (w : V) (hw : w ∈ s)
    (hout : ∀ i < k, c i ≠ w) (i : ℕ) (hi : i < k) (h1 : beat (c i) w)
    (h2 : if i + 1 < k then beat w (c (i + 1)) else beat w (c 0)) :
    Cyc beat s (k + 1) (fun j => if j ≤ i then c j else if j = i + 1 then w else c (j - 1)) := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp q hq e
    beta_reduce at e
    split_ifs at e with b1 b2 b3 b4 b5 b6 b7
    · exact a1 p (by omega) q (by omega) e
    · exact absurd e (hout p (by omega))
    · have := a1 p (by omega) (q - 1) (by omega) e; omega
    · exact absurd e.symm (hout q (by omega))
    · omega
    · exact absurd e.symm (hout (q - 1) (by omega))
    · have := a1 (p - 1) (by omega) q (by omega) e; omega
    · exact absurd e (hout (p - 1) (by omega))
    · have := a1 (p - 1) (by omega) (q - 1) (by omega) e; omega
  · intro p hp
    beta_reduce
    split_ifs
    · exact a2 p (by omega)
    · exact hw
    · exact a2 _ (by omega)
  · intro p hp
    beta_reduce
    rcases lt_trichotomy p i with b | b | b
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact a3 p (by omega)
    · subst b
      rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left rfl]; exact h1
    · by_cases b' : p = i + 1
      · subst b'
        rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        rw [ite_eq_left (by omega)] at h2; exact h2
      · rw [ite_eq_right (by omega), ite_eq_right b', ite_eq_right (by omega),
          ite_eq_right (by omega)]
        have := a3 (p - 1) (by omega)
        rwa [show p - 1 + 1 = p + 1 - 1 by omega] at this
  · beta_reduce
    rw [ite_eq_right (by omega : ¬ k + 1 - 1 ≤ i), ite_eq_left (Nat.zero_le i)]
    by_cases b : i + 1 < k
    · rw [ite_eq_right (by omega)]; exact a4
    · rw [ite_eq_left (by omega)]; rw [ite_eq_right b] at h2; exact h2

/-- Replace the last player of a cycle by two players d, u with d beating u. -/
lemma Cyc.replace {s : Finset V} {k : ℕ} {c : ℕ → V} (h : Cyc beat s k c) (hk : 2 ≤ k) (d u : V)
    (hd : d ∈ s) (hu : u ∈ s) (hdu : beat d u) (ne : d ≠ u) (hdo : ∀ i < k, c i ≠ d)
    (huo : ∀ i < k, c i ≠ u) (h1 : ∀ i < k, beat (c i) d) (h2 : ∀ i < k, beat u (c i)) :
    Cyc beat s (k + 1) (fun j => if j < k - 1 then c j else if j = k - 1 then d else u) := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp q hq e
    beta_reduce at e
    split_ifs at e with b1 b2 b3 b4 b5 b6 b7
    · exact a1 p (by omega) q (by omega) e
    · exact absurd e (hdo p (by omega))
    · exact absurd e (huo p (by omega))
    · exact absurd e.symm (hdo q (by omega))
    · omega
    · exact absurd e ne
    · exact absurd e.symm (huo q (by omega))
    · exact absurd e.symm ne
    · omega
  · intro p hp
    beta_reduce
    split_ifs
    · exact a2 p (by omega)
    · exact hd
    · exact hu
  · intro p hp
    beta_reduce
    by_cases b : p + 1 < k - 1
    · rw [ite_eq_left (by omega), ite_eq_left b]; exact a3 p (by omega)
    · by_cases b' : p + 1 = k - 1
      · rw [ite_eq_left (by omega), ite_eq_right b, ite_eq_left b']; exact h1 p (by omega)
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right b, ite_eq_right b']
        exact hdu
  · beta_reduce
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact h2 0 (by omega)

variable (ht : ∀ a b, a ≠ b → (beat a b ↔ ¬ beat b a))
include ht

/-- A group with at least two players and no clean cut has cycles of all lengths from 3 on. -/
lemma cycles {s : Finset V} (hs : 2 ≤ #s) (hc : NoCut beat s) :
    3 ≤ #s ∧ ∀ k, 3 ≤ k → k ≤ #s → ∃ c, Cyc beat s k c := by
  have start : ∃ c, Cyc beat s 3 c := by
    obtain ⟨v, hv⟩ : s.Nonempty := card_pos.mp (by omega)
    have hrest : ∃ x ∈ s, x ≠ v := exists_mem_ne (by omega) v
    -- some d with v beating d
    have hD : ∃ d ∈ s, d ≠ v ∧ beat v d := by
      by_contra hno
      push Not at hno
      obtain ⟨x, hx, hxv⟩ := hrest
      obtain ⟨u, hu, d, hd, hud⟩ := hc (s.erase v) (erase_subset _ _)
        ⟨x, mem_erase.mpr ⟨hxv, hx⟩⟩ ⟨v, by simp [hv]⟩
      rw [mem_erase] at hu
      have : d = v := by
        rw [mem_sdiff, mem_erase] at hd; by_contra h; exact hd.2 ⟨h, hd.1⟩
      subst this
      exact hud ((ht _ _ hu.1).mpr (hno u hu.2 hu.1))
    classical
    obtain ⟨d0, hd0, hd0v, hvd0⟩ := hD
    let D := s.filter fun x => x ≠ v ∧ beat v x
    -- cut: everybody outside D against D
    obtain ⟨u, hu, d, hd, hud⟩ := hc (s \ D) sdiff_subset
      ⟨v, by simp [D, hv]⟩ ⟨d0, by simp [D, hd0, hd0v, hvd0]⟩
    have hd' : d ∈ s ∧ d ≠ v ∧ beat v d := by
      rw [mem_sdiff, mem_sdiff] at hd
      have : d ∈ D := by by_contra h; exact hd.2 ⟨hd.1, h⟩
      simpa [D] using this
    have hu' : u ∈ s ∧ u ∉ D := by rwa [mem_sdiff] at hu
    have huv : u ≠ v := fun e => by subst e; exact hud hd'.2.2
    have hbuv : beat u v := (ht _ _ huv).mpr fun h => hu'.2 (by simp [D, hu'.1, huv, h])
    have hne : d ≠ u := fun e => by
      subst e
      exact (ht _ _ hd'.2.1).mp hbuv hd'.2.2
    have hdu : beat d u := (ht _ _ hne).mpr hud
    refine ⟨fun i => if i = 0 then v else if i = 1 then d else u, ?_, ?_, ?_, ?_⟩
    · intro p hp q hq
      interval_cases p <;> interval_cases q <;>
        simp [huv, huv.symm, hd'.2.1, hd'.2.1.symm, hne, hne.symm]
    · intro p hp
      interval_cases p <;> simp [hv, hd'.1, hu'.1]
    · intro p hp
      have : p < 2 := by omega
      interval_cases p <;> simp [hd'.2.2, hdu]
    · simpa using hbuv
  have h3 : 3 ≤ #s := by
    obtain ⟨c, c1, c2, -⟩ := start
    have := card_le_card_of_injOn (s := range 3) (t := s) c
      (fun i hi => c2 i (mem_range.mp hi))
      (fun i hi j hj h => c1 i (mem_range.mp hi) j (mem_range.mp hj) h)
    rwa [card_range] at this
  refine ⟨h3, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => start
  | succ k hk ih =>
    intro hks
    obtain ⟨c, hcyc⟩ := ih (by omega)
    have hcyc' := hcyc
    obtain ⟨c1, c2, c3, c4⟩ := hcyc
    by_cases case1 : ∃ w ∈ s, (∀ i < k, c i ≠ w) ∧ (∃ i < k, beat (c i) w) ∧ ∃ i < k, beat w (c i)
    · obtain ⟨w, hw, hout, ⟨p, hp, hpw⟩, ⟨q, hq, hwq⟩⟩ := case1
      by_cases step : ∃ i, i + 1 < k ∧ beat (c i) w ∧ beat w (c (i + 1))
      · obtain ⟨i, hi, h1, h2⟩ := step
        exact ⟨_, hcyc'.insert beat w hw hout i (by omega) h1 (by rwa [ite_eq_left hi])⟩
      · push Not at step
        have up : ∀ i, i < k → ∀ j, i ≤ j → j < k → beat (c i) w → beat (c j) w := by
          intro i hi j hij
          induction j, hij using Nat.le_induction with
          | base => exact fun _ h => h
          | succ j _ ihj =>
            intro hj h
            exact (ht _ _ (hout _ hj)).mpr (step j hj (ihj (by omega) h))
        have hlast : beat (c (k - 1)) w := up p hp _ (by omega) (by omega) hpw
        have hfirst : beat w (c 0) := by
          by_contra h
          have h0 := (ht _ _ (hout 0 (by omega))).mpr h
          have := up 0 (by omega) q (by omega) hq h0
          exact (ht _ _ (hout q hq)).mp this hwq
        exact ⟨_, hcyc'.insert beat w hw hout (k - 1) (by omega) hlast
          (by rwa [ite_eq_right (by omega)])⟩
    · push Not at case1
      classical
      let C := (range k).image c
      have hCs : C ⊆ s := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact c2 i (mem_range.mp hi)
      have hCcard : #C ≤ k := card_image_le.trans (card_range k).le
      have hC : ∀ i < k, c i ∈ C := fun i hi => mem_image_of_mem _ (mem_range.mpr hi)
      let L := s.filter fun x => x ∉ C ∧ ∀ i < k, beat (c i) x
      let H := s.filter fun x => x ∉ C ∧ ∀ i < k, beat x (c i)
      have hsplit : ∀ x ∈ s, x ∉ C → x ∈ L ∨ x ∈ H := by
        intro x hx hxC
        have hout : ∀ i < k, c i ≠ x := fun i hi e => hxC (e ▸ hC i hi)
        by_cases h : ∃ i < k, beat (c i) x
        · left
          simp only [L, mem_filter]
          exact ⟨hx, hxC, fun i hi => (ht _ _ (hout i hi)).mpr (case1 x hx hout h i hi)⟩
        · right
          push Not at h
          simp only [H, mem_filter]
          exact ⟨hx, hxC, fun i hi => (ht _ _ (hout i hi).symm).mpr (h i hi)⟩
      obtain ⟨x, hx, hxC⟩ : ∃ x ∈ s, x ∉ C := exists_mem_notMem_of_card_lt_card (by omega)
      have hHne : H.Nonempty := by
        by_contra hno
        rw [not_nonempty_iff_eq_empty] at hno
        obtain ⟨u, hu, d, hd, hud⟩ := hc C hCs ⟨c 0, hC 0 (by omega)⟩ ⟨x, mem_sdiff.mpr ⟨hx, hxC⟩⟩
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
        rw [mem_sdiff] at hd
        rcases hsplit d hd.1 hd.2 with h | h
        · exact hud ((mem_filter.mp h).2.2 i (mem_range.mp hi))
        · rw [hno] at h; exact absurd h (notMem_empty _)
      have h0 : c 0 ∉ H := fun h => (mem_filter.mp h).2.1 (hC 0 (by omega))
      obtain ⟨u, hu, d, hd, hud⟩ := hc H (filter_subset _ _) hHne
        ⟨c 0, mem_sdiff.mpr ⟨c2 0 (by omega), h0⟩⟩
      rw [mem_sdiff] at hd
      have hu' := mem_filter.mp hu
      have hdC : d ∉ C := by
        intro h
        obtain ⟨i, hi, rfl⟩ := mem_image.mp h
        exact hud (hu'.2.2 i (mem_range.mp hi))
      have hdL := mem_filter.mp ((hsplit d hd.1 hdC).resolve_right hd.2)
      have hne : d ≠ u := fun e => hd.2 (e ▸ hu)
      exact ⟨_, hcyc'.replace beat (by omega) d u hd.1 hu'.1 ((ht _ _ hne).mpr hud) hne
        (fun i hi e => hdC (e ▸ hC i hi)) (fun i hi e => hu'.2.1 (e ▸ hC i hi))
        hdL.2.2 hu'.2.2⟩

/-- Ordering a set of players, lowest first. -/
lemma order (M : ℕ) (hM : 1 < M)
    (hno : ∀ s : Finset V, ∀ c, ¬ Cyc beat s (M + 1) c) :
    ∀ n, ∀ s : Finset V, #s = n → ∃ l : List V, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ s) ∧
      ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), j + (M - 1) ≤ i → beat l[i] l[j] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    by_cases hc : NoCut beat s
    · have hsM : #s ≤ M := by
        by_contra h
        obtain ⟨-, h2⟩ := cycles beat ht (by omega) hc
        obtain ⟨c, hc⟩ := h2 (M + 1) (by omega) (by omega)
        exact hno s c hc
      by_cases heq : #s = M
      · have : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ beat x y := by
          obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < #s)
          by_cases h : beat a b
          · exact ⟨a, ha, b, hb, hab, h⟩
          · exact ⟨b, hb, a, ha, hab.symm, (ht _ _ hab.symm).mpr h⟩
        obtain ⟨x, hx, y, hy, hxy, hb⟩ := this
        have hlen : (y :: ((s.erase x).erase y).toList ++ [x]).length = M := by
          simp only [List.length_append, List.length_cons, List.length_nil, length_toList]
          rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx]
          omega
        refine ⟨y :: ((s.erase x).erase y).toList ++ [x], ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨List.nodup_cons.mpr ⟨by simp, nodup_toList _⟩, by simp, ?_⟩
          intro a ha b hb e
          simp only [List.mem_cons, mem_toList, mem_erase, List.mem_singleton,
            List.not_mem_nil, or_false] at ha hb
          subst hb; subst e
          rcases ha with ha | ha
          · exact hxy ha
          · exact ha.2.1 rfl
        · intro z
          simp only [List.mem_append, List.mem_cons, mem_toList, mem_erase,
            List.not_mem_nil, or_false]
          constructor
          · rintro ((rfl | h) | rfl)
            · exact hy
            · exact h.2.2
            · exact hx
          · intro h
            by_cases h1 : z = x
            · exact Or.inr h1
            · by_cases h2 : z = y
              · exact Or.inl (Or.inl h2)
              · exact Or.inl (Or.inr ⟨h2, h1, h⟩)
        · intro i j hi hj hij
          have hj0 : j = 0 := by omega
          have hi' : i = (y :: ((s.erase x).erase y).toList).length := by
            rw [List.length_append] at hlen hi
            simp only [List.length_singleton] at hlen hi
            omega
          subst hj0; subst hi'
          rw [List.getElem_concat_length rfl]
          exact hb
      · refine ⟨s.toList, nodup_toList _, fun x => mem_toList, fun i j hi hj hij => ?_⟩
        rw [length_toList] at hi
        omega
    · unfold NoCut at hc
      push Not at hc
      obtain ⟨U, hU, hUne, hDne, hbeat⟩ := hc
      have hcard := card_sdiff_add_card_eq_card hU
      have p1 := card_pos.mpr hUne
      have p2 := card_pos.mpr hDne
      obtain ⟨l1, a1, a2, a3⟩ := ih #(s \ U) (by omega) _ rfl
      obtain ⟨l2, b1, b2, b3⟩ := ih #U (by omega) _ rfl
      refine ⟨l1 ++ l2, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨a1, b1, fun x hx y hy e => ?_⟩
        subst e
        exact (mem_sdiff.mp ((a2 x).mp hx)).2 ((b2 x).mp hy)
      · intro x
        rw [List.mem_append, a2, b2, mem_sdiff]
        constructor
        · rintro (h | h)
          · exact h.1
          · exact hU h
        · intro h
          by_cases hx : x ∈ U
          · exact Or.inr hx
          · exact Or.inl ⟨h, hx⟩
      · intro i j hi hj hij
        rw [List.length_append] at hi hj
        by_cases h1 : i < l1.length
        · rw [List.getElem_append_left h1, List.getElem_append_left (by omega)]
          exact a3 i j h1 _ hij
        · by_cases h2 : j < l1.length
          · rw [List.getElem_append_right (by omega), List.getElem_append_left h2]
            exact hbeat _ ((b2 _).mp (List.getElem_mem _)) _ ((a2 _).mp (List.getElem_mem _))
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            exact b3 _ _ _ _ (by omega)
end

/-- USA TST 2009 Problem 6. Let N > M > 1. In a tournament of N players (`beat a b` means that a
beat b; for two different players exactly one beat the other) suppose that for all different
players P 0, …, P M with P (i-1) beating P i for i = 1, …, M, also P 0 beat P M. Then the players
can be numbered so that a player with number a beat a player with number b whenever
a ≥ b + M - 1. (`player a` is the player with number a. The numbers here run from 0 to N - 1
instead of 1 to N, which changes no difference a - b.) -/
theorem tst2009_p6 (N M : ℕ) (hM : 1 < M) (_hN : M < N) (beat : Fin N → Fin N → Prop)
    (ht : ∀ a b, a ≠ b → (beat a b ↔ ¬ beat b a))
    (hP : ∀ P : Fin (M + 1) → Fin N, Function.Injective P →
      (∀ i : Fin M, beat (P i.castSucc) (P i.succ)) → beat (P 0) (P (Fin.last M))) :
    ∃ player : Fin N ≃ Fin N, ∀ a b : Fin N, (a : ℕ) ≥ b + M - 1 → beat (player a) (player b) := by
  classical
  have hno : ∀ s : Finset (Fin N), ∀ c, ¬ Cyc beat s (M + 1) c := by
    rintro s c ⟨c1, -, c3, c4⟩
    have h := hP (fun i => c i) (fun i j e => Fin.ext (c1 i i.2 j j.2 e))
      (fun i => c3 i (by omega))
    simp only [Fin.val_zero, Fin.val_last] at h
    rw [Nat.add_sub_cancel] at c4
    exact (ht _ _ (fun e => by have := c1 0 (by omega) M (by omega) e; omega)).mp h c4
  obtain ⟨l, h1, h2, h3⟩ := order beat ht M hM hno _ univ rfl
  have hlen : l.length = N := by
    have : l.toFinset = univ := by ext x; simp [h2]
    rw [← List.toFinset_card_of_nodup h1, this, card_univ, Fintype.card_fin]
  let g : Fin N → Fin N := fun i => l[(i : ℕ)]'(by rw [hlen]; exact i.2)
  have hg : Function.Injective g := fun i j e =>
    Fin.ext ((List.Nodup.getElem_inj_iff h1).mp e)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), fun a b hab => ?_⟩
  exact h3 a b _ _ (by omega)

#print axioms tst2009_p6
