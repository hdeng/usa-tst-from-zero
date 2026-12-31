import Mathlib

open SimpleGraph

variable {V : Type*}

/-- The graph G': two different vertices are joined when they have a common neighbor in G. -/
def two (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ w, G.Adj u w ∧ G.Adj v w
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h' => ⟨h'.2, h'.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Triangles with an order of the corners. -/
def Tri (G : SimpleGraph V) : Set (V × V × V) :=
  {t | G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2}

lemma tri_sub (G : SimpleGraph V) : Tri G ⊆ Tri (two G) := by
  rintro ⟨a, b, c⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  exact ⟨⟨h1.ne, c, h3, h2⟩, ⟨h2.ne, a, h1.symm, h3.symm⟩, ⟨h3.ne, b, h1, h2.symm⟩⟩

lemma tri_iso {G H : SimpleGraph V} (e : G ≃g H) : (Tri G).ncard = (Tri H).ncard := by
  refine Set.ncard_congr (fun t _ => (e t.1, e t.2.1, e t.2.2)) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ ⟨h1, h2, h3⟩
    exact ⟨e.map_rel_iff.mpr h1, e.map_rel_iff.mpr h2, e.map_rel_iff.mpr h3⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ _ _ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · rintro ⟨a, b, c⟩ ⟨h1, h2, h3⟩
    refine ⟨(e.symm a, e.symm b, e.symm c), ⟨e.symm.map_rel_iff.mpr h1, e.symm.map_rel_iff.mpr h2,
      e.symm.map_rel_iff.mpr h3⟩, by simp⟩

lemma two_reach {G : SimpleGraph V} {u v : V} (h : (two G).Reachable u v) : G.Reachable u v := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Reachable.refl _
  | tail _ h ih =>
    obtain ⟨-, w, h1, h2⟩ := h
    exact ih.trans (h1.reachable.trans h2.symm.reachable)

/-- A set that is closed under steps contains everything that can be reached. -/
lemma reach_closed {G : SimpleGraph V} (P : V → Prop) (hP : ∀ u v, P u → G.Adj u v → P v) {u v : V}
    (hu : P u) (h : G.Reachable u v) : P v := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hu
  | tail _ h ih => exact hP _ _ ih h

/-- Pieces of G' lie in pieces of G. -/
def pieceMap (G : SimpleGraph V) : (two G).ConnectedComponent → G.ConnectedComponent :=
  Quot.lift (fun v => G.connectedComponentMk v) fun _ _ h => ConnectedComponent.sound (two_reach h)

lemma pieceMap_surj (G : SimpleGraph V) : Function.Surjective (pieceMap G) := by
  intro C
  obtain ⟨v, rfl⟩ := C.exists_rep
  exact ⟨(two G).connectedComponentMk v, rfl⟩

section
variable {G : SimpleGraph V}

/-- A map of one piece that carries G to G'. -/
def Good (G : SimpleGraph V) (r : V) (φ : V → V) : Prop :=
  (∀ u, G.Reachable r u → G.Reachable r (φ u)) ∧
  (∀ u v, G.Reachable r u → G.Reachable r v → φ u = φ v → u = v) ∧
  ∀ u v, G.Reachable r u → G.Reachable r v → (G.Adj u v ↔ (two G).Adj (φ u) (φ v))

/-- A piece with a vertex of degree at least 3 is complete. -/
lemma big_piece (hP : ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a ≠ b → b ≠ c → a ≠ c →
    G.Adj a b) (r v a b c : V) (hr : G.Reachable r v) (ha : G.Adj v a) (hb : G.Adj v b)
    (hc : G.Adj v c) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : Good G r id := by
  -- two different neighbors of v are adjacent
  have third : ∀ x y, ∃ z, G.Adj v z ∧ z ≠ x ∧ z ≠ y := by
    intro x y
    by_cases h1 : a ≠ x ∧ a ≠ y
    · exact ⟨a, ha, h1⟩
    by_cases h2 : b ≠ x ∧ b ≠ y
    · exact ⟨b, hb, h2⟩
    refine ⟨c, hc, fun h => ?_, fun h => ?_⟩
    · subst h
      have e1 : a = y := by by_contra h; exact h1 ⟨hac, h⟩
      have e2 : b = y := by by_contra h; exact h2 ⟨hbc, h⟩
      exact hab (e1.trans e2.symm)
    · subst h
      have e1 : a = x := by by_contra h; exact h1 ⟨h, hac⟩
      have e2 : b = x := by by_contra h; exact h2 ⟨h, hbc⟩
      exact hab (e1.trans e2.symm)
  have hnn : ∀ x y, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y := by
    intro x y hx hy hxy
    obtain ⟨z, hz, h1, h2⟩ := third x y
    exact hP v x y z hx hy hz hxy h2.symm h1.symm
  have hall : ∀ u, G.Reachable r u → u = v ∨ G.Adj v u := by
    intro u hu
    refine reach_closed (fun u => u = v ∨ G.Adj v u) ?_ (Or.inl rfl) (hr.symm.trans hu)
    rintro x y (rfl | hx) hxy
    · exact Or.inr hxy
    · by_cases hyv : y = v
      · exact Or.inl hyv
      · right
        obtain ⟨z, hz, h1, h2⟩ := third x y
        exact hP x v y z hx.symm hxy (hnn x z hx hz h1.symm) (Ne.symm hyv) h2.symm hz.ne
  have hcomp : ∀ x y, G.Reachable r x → G.Reachable r y → x ≠ y → G.Adj x y := by
    intro x y hx hy hxy
    rcases hall x hx with rfl | h1 <;> rcases hall y hy with rfl | h2
    · exact absurd rfl hxy
    · exact h2
    · exact h1.symm
    · exact hnn x y h1 h2 hxy
  refine ⟨fun u h => h, fun u v _ _ h => h, fun x y hx hy => ⟨fun h => ⟨h.ne, ?_⟩, fun h =>
    hcomp x y hx hy h.1⟩⟩
  -- a third vertex
  have hz : ∃ z, G.Reachable r z ∧ z ≠ x ∧ z ≠ y := by
    by_cases h1 : v ≠ x ∧ v ≠ y
    · exact ⟨v, hr, h1⟩
    · obtain ⟨z, hz, h2, h3⟩ := third x y
      exact ⟨z, hr.trans hz.reachable, h2, h3⟩
  obtain ⟨z, hz, h1, h2⟩ := hz
  exact ⟨z, hcomp x z hx hz h1.symm, hcomp y z hy hz h2.symm⟩

/-- A path-like piece falls apart in G': no vertex can have exactly one neighbor. -/
lemma no_end (hB : ∀ u v, G.Reachable u v → (two G).Reachable u v) (x y : V) (hxy : G.Adj x y)
    (hx : ∀ z, G.Adj x z → z = y)
    (h2 : ∀ v, G.Reachable x v → ∀ a b c, G.Adj v a → G.Adj v b → G.Adj v c → a = b ∨ b = c ∨ a = c) :
    False := by
  have hstep : ∀ u v, G.Adj u v → G.Reachable x u → G.dist x v ≤ G.dist x u + 1 := by
    intro u v h hu
    have := (h.reachable.dist_triangle_right x)
    rw [dist_eq_one_iff_adj.mpr h] at this
    exact this
  have pred : ∀ v, G.Reachable x v → v ≠ x → ∃ u, G.Adj u v ∧ G.Reachable x u ∧
      G.dist x v = G.dist x u + 1 := by
    intro v hv hne
    obtain ⟨p, hp⟩ := hv.symm.exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hne
    | cons h q =>
      rename_i u
      have hu : G.Reachable x u := hv.trans h.reachable
      refine ⟨u, h.symm, hu, ?_⟩
      have h1 := hstep u v h.symm hu
      have h2 := dist_le q
      rw [Walk.length_cons, SimpleGraph.dist_comm] at hp
      rw [SimpleGraph.dist_comm] at h2
      omega
  -- different vertices have different distances from x
  have uniq : ∀ d, ∀ u v, G.Reachable x u → G.Reachable x v → G.dist x u = d → G.dist x v = d →
      u = v := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro u v hu hv h1 h3
      by_cases hux : u = x
      · subst hux
        rw [SimpleGraph.dist_self] at h1
        subst h1
        exact (hv.dist_eq_zero_iff.mp h3)
      · by_cases hvx : v = x
        · subst hvx
          rw [SimpleGraph.dist_self] at h3
          subst h3
          exact (hu.dist_eq_zero_iff.mp h1).symm
        · obtain ⟨u', a1, a2, a3⟩ := pred u hu hux
          obtain ⟨v', b1, b2, b3⟩ := pred v hv hvx
          have e : u' = v' := ih (d - 1) (by omega) u' v' a2 b2 (by omega) (by omega)
          subst e
          by_cases hw : u' = x
          · subst hw
            rw [hx u a1, hx v b1]
          · obtain ⟨w, c1, c2, c3⟩ := pred u' a2 hw
            rcases h2 u' a2 u v w a1 b1 c1.symm with h | h | h
            · exact h
            · subst h; omega
            · subst h; omega
  have hpar : ∀ v, (two G).Reachable x v → G.dist x v % 2 = 0 := by
    intro v hv
    refine (reach_closed (fun v => G.Reachable x v ∧ G.dist x v % 2 = 0) ?_
      ⟨Reachable.refl _, by rw [SimpleGraph.dist_self]⟩ hv).2
    rintro u v ⟨hu, hpu⟩ ⟨hne, w, h3, h4⟩
    have hw : G.Reachable x w := hu.trans h3.reachable
    have hv : G.Reachable x v := hw.trans h4.symm.reachable
    refine ⟨hv, ?_⟩
    have hwx : w ≠ x := by
      rintro rfl
      exact hne ((hx u h3.symm).trans (hx v h4.symm).symm)
    obtain ⟨p, p1, p2, p3⟩ := pred w hw hwx
    have n1 : G.dist x u ≠ G.dist x v := fun e => hne (uniq _ u v hu hv rfl e.symm)
    have n2 : G.dist x u ≠ G.dist x w := fun e => h3.ne (uniq _ u w hu hw rfl e.symm)
    have n3 : G.dist x v ≠ G.dist x w := fun e => h4.ne (uniq _ v w hv hw rfl e.symm)
    have s1 := hstep u w h3 hu
    have s2 := hstep v w h4 hv
    have s3 := hstep w u h3.symm hw
    have s4 := hstep w v h4.symm hw
    omega
  have := hpar y (hB x y hxy.reachable)
  rw [dist_eq_one_iff_adj.mpr hxy] at this
  omega

/-- A piece where every vertex has exactly two neighbors. -/
lemma ring_piece [Finite V] (hB : ∀ u v, G.Reachable u v → (two G).Reachable u v) (r : V)
    (h2 : ∀ b, G.Reachable r b → ∀ a, G.Adj b a → ∃ z, z ≠ a ∧ ∀ y, G.Adj b y ↔ y = a ∨ y = z)
    (r' : V) (hrr : G.Adj r r') : ∃ φ, Good G r φ := by
  classical
  -- walk around
  obtain ⟨c, c0, base, nb⟩ : ∃ c : ℕ → V, c 0 = r ∧
      (∀ i, G.Reachable r (c i) ∧ G.Adj (c i) (c (i + 1))) ∧
      ∀ i, c (i + 2) ≠ c i ∧ ∀ y, G.Adj (c (i + 1)) y ↔ y = c i ∨ y = c (i + 2) := by
    let nxt : V → V → V := fun a b =>
      if h : ∃ z, z ≠ a ∧ ∀ y, G.Adj b y ↔ y = a ∨ y = z then h.choose else a
    let st : ℕ → V × V := fun i => Nat.rec (r, r') (fun _ s => (s.2, nxt s.1 s.2)) i
    let c : ℕ → V := fun i => (st i).1
    have c2 : ∀ i, c (i + 2) = nxt (c i) (c (i + 1)) := fun i => rfl
    have base : ∀ i, G.Reachable r (c i) ∧ G.Adj (c i) (c (i + 1)) := by
      intro i
      induction i with
      | zero => exact ⟨Reachable.refl _, hrr⟩
      | succ i ih =>
        have hr := ih.1.trans ih.2.reachable
        refine ⟨hr, ?_⟩
        have hex := h2 _ hr _ ih.2.symm
        have e : c (i + 1 + 1) = hex.choose := (c2 i).trans (dite_eq_left hex)
        rw [e, hex.choose_spec.2]
        exact Or.inr rfl
    refine ⟨c, rfl, base, fun i => ?_⟩
    have hex := h2 _ (base (i + 1)).1 _ (base i).2.symm
    have e : c (i + 2) = hex.choose := (c2 i).trans (dite_eq_left hex)
    rw [e]; exact hex.choose_spec
  -- no reflection
  have refl : ∀ d i j, j = i + d → 0 < d → c i = c j → c (i + 1) = c (j - 1) → False := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i j hij hd e1 e2
      by_cases h1 : d = 1
      · subst h1; subst hij; exact (base i).2.ne e1
      · by_cases h3 : d = 2
        · subst h3; subst hij; exact (nb i).1 e1.symm
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
          refine ih (d - 2) (by omega) (i + 1) (k + 1) (by omega) (by omega) e2 ?_
          have a1 : G.Adj (c (k + 1)) (c (i + 2)) := by
            have : c (k + 1) = c (i + 1) := e2.symm
            rw [this]; exact (base (i + 1)).2
          rcases ((nb k).2 _).mp a1 with h | h
          · exact h
          · exact absurd (h.trans e1.symm) (nb i).1
  have fwd : ∀ i j, i < j → c i = c j → c (i + 1) = c (j + 1) := by
    intro i j hij e
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have a1 : G.Adj (c (k + 1)) (c (i + 1)) := by rw [← e]; exact (base i).2
    rcases ((nb k).2 _).mp a1 with h | h
    · exact absurd h fun h => refl (k + 1 - i) i (k + 1) (by omega) (by omega) e h
    · exact h
  have fwds : ∀ t i j, i < j → c i = c j → c (i + t) = c (j + t) := by
    intro t
    induction t with
    | zero => intro i j _ e; exact e
    | succ t ih => intro i j hij e; exact fwd (i + t) (j + t) (by omega) (ih i j hij e)
  have bwd : ∀ i j, i < j → c (i + 1) = c (j + 1) → c i = c j := by
    intro i j hij e
    have a1 : G.Adj (c (j + 1)) (c i) := by rw [← e]; exact (base i).2.symm
    rcases ((nb j).2 _).mp a1 with h | h
    · exact h
    · have h3 := fwd (i + 1) (j + 1) (by omega) e
      exact absurd (h3.trans h.symm) (nb i).1
  have bwds : ∀ t i j, i < j → c (i + t) = c (j + t) → c i = c j := by
    intro t
    induction t with
    | zero => intro i j _ e; exact e
    | succ t ih => intro i j hij e; exact ih i j hij (bwd (i + t) (j + t) (by omega) e)
  -- the period
  have hper : ∃ m, 0 < m ∧ c m = c 0 := by
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite c
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, (bwds i 0 (j - i) (by omega) ?_).symm⟩
      rw [zero_add, Nat.sub_add_cancel h.le]; exact e
    · refine ⟨i - j, by omega, (bwds j 0 (i - j) (by omega) ?_).symm⟩
      rw [zero_add, Nat.sub_add_cancel h.le]; exact e.symm
  obtain ⟨m, ⟨hm0, hm⟩, hmin⟩ : ∃ m, (0 < m ∧ c m = c 0) ∧ ∀ k < m, ¬ (0 < k ∧ c k = c 0) :=
    ⟨Nat.find hper, Nat.find_spec hper, fun k hk => Nat.find_min hper hk⟩
  have hadd : ∀ i, c (i + m) = c i := by
    intro i
    have := fwds i 0 m hm0 hm.symm
    rw [zero_add, add_comm m] at this
    exact this.symm
  have hmul : ∀ k i, c (i + k * m) = c i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih => intro i; rw [Nat.succ_mul, ← add_assoc, hadd, ih]
  have hmod : ∀ i, c (i % m) = c i := by
    intro i
    have := hmul (i / m) (i % m)
    rw [mul_comm, Nat.mod_add_div] at this
    exact this.symm
  have hiff : ∀ i j, c i = c j ↔ i ≡ j [MOD m] := by
    have half : ∀ i j, i < j → c i = c j → i ≡ j [MOD m] := by
      intro i j hij e
      have h0 : c 0 = c (j - i) := bwds i 0 (j - i) (by omega) (by
        rw [zero_add, Nat.sub_add_cancel hij.le]; exact e)
      rw [← hmod (j - i)] at h0
      have h3 := hmin ((j - i) % m) (Nat.mod_lt _ hm0)
      have h4 : (j - i) % m = 0 := by
        by_contra h; exact h3 ⟨Nat.pos_of_ne_zero h, h0.symm⟩
      exact (Nat.modEq_iff_dvd' hij.le).mpr (Nat.dvd_of_mod_eq_zero h4)
    intro i j
    constructor
    · intro e
      rcases lt_trichotomy i j with h | h | h
      · exact half i j h e
      · rw [h]
      · exact (half j i h e.symm).symm
    · intro h
      rw [← hmod i, ← hmod j, h]
  -- all vertices of the piece are visited
  have hall : ∀ u, G.Reachable r u → ∃ i, c i = u := by
    intro u hu
    refine reach_closed (fun u => ∃ i, c i = u) ?_ ⟨0, c0⟩ hu
    rintro x y ⟨i, rfl⟩ hxy
    have hi : c i = c (i + m - 1 + 1) := by
      rw [Nat.sub_add_cancel (by omega), hadd]
    rw [hi] at hxy
    rcases ((nb _).2 _).mp hxy with h | h
    · exact ⟨_, h.symm⟩
    · exact ⟨_, h.symm⟩
  -- the period is odd
  have hoddm : m % 2 = 1 := by
    have : ∃ i, i % 2 = 0 ∧ c i = c 1 := by
      refine reach_closed (G := two G) (fun u => ∃ i, i % 2 = 0 ∧ c i = u) ?_ ⟨0, rfl, c0⟩
        (hB r (c 1) (base 1).1)
      rintro x y ⟨i, hi, rfl⟩ ⟨hne, w, h3, h4⟩
      have hi' : c i = c (i + 2 * m - 1 + 1) := by
        rw [Nat.sub_add_cancel (by omega), hmul]
      rw [hi'] at h3
      have h5 := h4.symm
      rcases ((nb _).2 _).mp h3 with h | h
      · rw [h, show i + 2 * m - 1 = i + 2 * m - 2 + 1 by omega] at h5
        rcases ((nb _).2 _).mp h5 with h | h
        · exact ⟨_, by omega, h.symm⟩
        · exact ⟨_, by omega, h.symm⟩
      · rw [h, show i + 2 * m - 1 + 2 = i + 2 * m + 1 by omega] at h5
        rcases ((nb _).2 _).mp h5 with h | h
        · exact ⟨_, by omega, h.symm⟩
        · exact ⟨_, by omega, h.symm⟩
    obtain ⟨i, hi, e⟩ := this
    have h3 := (hiff i 1).mp e
    by_contra hm2
    have h4 : 2 ∣ m := by omega
    have h5 := h3.of_dvd h4
    unfold Nat.ModEq at h5
    omega
  have hcop : Nat.Coprime m 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left, Nat.odd_iff]; exact hoddm
  -- double the index
  let idx : V → ℕ := fun u => if h : ∃ i, c i = u then h.choose else 0
  have hidx : ∀ u, G.Reachable r u → c (idx u) = u := by
    intro u hu
    have h := hall u hu
    have e : idx u = h.choose := dite_eq_left h
    rw [e]; exact h.choose_spec
  refine ⟨fun u => c (2 * idx u), fun u _ => (base _).1, fun u v hu hv e => ?_, fun u v hu hv => ?_⟩
  · have h3 := (hiff _ _).mp e
    have h4 := Nat.ModEq.cancel_left_of_coprime hcop h3
    rw [← hidx u hu, ← hidx v hv]
    exact (hiff _ _).mpr h4
  · obtain ⟨i, hi⟩ : ∃ i, i = idx u := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, j = idx v := ⟨_, rfl⟩
    have key : ∀ i j, c j = c (i + 1) → (two G).Adj (c (2 * i)) (c (2 * j)) := by
      intro i j e
      have h3 : 2 * j ≡ 2 * i + 2 [MOD m] := by
        have := ((hiff _ _).mp e).mul_left 2
        rwa [mul_add, mul_one] at this
      rw [(hiff _ _).mpr h3]
      exact ⟨(nb _).1.symm, c (2 * i + 1), (base _).2, (base _).2.symm⟩
    have key' : ∀ i j, c (2 * j) = c (2 * i + 2) → G.Adj (c i) (c j) := by
      intro i j e
      have h3 := (hiff _ _).mp e
      have h4 : 2 * j ≡ 2 * (i + 1) [MOD m] := by rwa [mul_add, mul_one]
      rw [(hiff _ _).mpr (Nat.ModEq.cancel_left_of_coprime hcop h4)]
      exact (base i).2
    beta_reduce
    rw [← hi, ← hj, ← hidx u hu, ← hidx v hv, ← hi, ← hj]
    constructor
    · intro h
      have hi' : c i = c (i + m - 1 + 1) := by rw [Nat.sub_add_cancel (by omega), hadd]
      rw [hi'] at h
      rcases ((nb _).2 _).mp h with h | h
      · refine (key j i ?_).symm
        rw [hi']
        exact (hiff _ _).mpr (((hiff _ _).mp h).add_right 1).symm
      · refine key i j ?_
        rw [h, show i + m - 1 + 2 = i + 1 + m by omega, hadd]
    · rintro ⟨hne, w, h3, h4⟩
      have hw : G.Reachable r w := (base _).1.trans h3.reachable
      obtain ⟨k, rfl⟩ := hall w hw
      have hk : c k = c (k + m - 1 + 1) := by rw [Nat.sub_add_cancel (by omega), hadd]
      rw [hk] at h3 h4
      rcases ((nb _).2 _).mp h3.symm with a | a <;> rcases ((nb _).2 _).mp h4.symm with b | b
      · exact absurd (a.trans b.symm) hne
      · refine key' i j (b.trans ?_)
        exact (hiff _ _).mpr (((hiff _ _).mp a).add_right 2).symm
      · refine (key' j i (a.trans ?_)).symm
        exact (hiff _ _).mpr (((hiff _ _).mp b).add_right 2).symm
      · exact absurd (a.trans b.symm) hne
end

/-- USA TST 2020 Problem 4. For a finite simple graph G let `two G` (written G' in the problem) be
the graph on the same vertices in which two different vertices are joined exactly when they have a
common neighbor in G. If G is isomorphic to (G')', then G is isomorphic to G'. -/
theorem tst2020_p4 {V : Type*} [Finite V] (G : SimpleGraph V) (h : Nonempty (G ≃g two (two G))) :
    Nonempty (G ≃g two G) := by
  classical
  obtain ⟨e⟩ := h
  -- triangles
  have t1 := Set.ncard_le_ncard (tri_sub G) (Set.toFinite _)
  have t2 := Set.ncard_le_ncard (tri_sub (two G)) (Set.toFinite _)
  have t3 := tri_iso e
  have hT : Tri G = Tri (two G) := Set.eq_of_subset_of_ncard_le (tri_sub G) (by omega) (Set.toFinite _)
  have hP : ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a ≠ b → b ≠ c → a ≠ c → G.Adj a b := by
    intro v a b c ha hb hc hab hbc hac
    have : (a, b, c) ∈ Tri (two G) := ⟨⟨hab, v, ha.symm, hb.symm⟩, ⟨hbc, v, hb.symm, hc.symm⟩,
      ⟨hac, v, ha.symm, hc.symm⟩⟩
    rw [← hT] at this
    exact this.1
  -- pieces
  have hB : ∀ u v, G.Reachable u v → (two G).Reachable u v := by
    have c1 := Nat.card_le_card_of_surjective _ (pieceMap_surj G)
    have c2 := Nat.card_le_card_of_surjective _ (pieceMap_surj (two G))
    have c3 : Nat.card G.ConnectedComponent = Nat.card (two (two G)).ConnectedComponent :=
      Nat.card_congr e.connectedComponentEquiv
    have hbij := (Function.Surjective.bijective_of_nat_card_le (pieceMap_surj G) (by omega))
    intro u v huv
    exact ConnectedComponent.exact (hbij.1 (a₁ := (two G).connectedComponentMk u)
      (a₂ := (two G).connectedComponentMk v) (ConnectedComponent.sound huv))
  -- every piece
  have piece : ∀ r, ∃ φ, Good G r φ := by
    intro r
    by_cases hbig : ∃ v, G.Reachable r v ∧ ∃ a b c, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ a ≠ b ∧
        b ≠ c ∧ a ≠ c
    · obtain ⟨v, hr, a, b, c, ha, hb, hc, h1, h2, h3⟩ := hbig
      exact ⟨id, big_piece hP r v a b c hr ha hb hc h1 h2 h3⟩
    · have h2 : ∀ v, G.Reachable r v → ∀ a b c, G.Adj v a → G.Adj v b → G.Adj v c →
          a = b ∨ b = c ∨ a = c := by
        intro v hv a b c ha hb hc
        by_contra hno
        push Not at hno
        exact hbig ⟨v, hv, a, b, c, ha, hb, hc, hno.1, hno.2.1, hno.2.2⟩
      by_cases hsing : ∃ r', G.Adj r r'
      · obtain ⟨r', hrr⟩ := hsing
        refine ring_piece hB r ?_ r' hrr
        intro b hb a hba
        by_cases hz : ∃ z, G.Adj b z ∧ z ≠ a
        · obtain ⟨z, hz, hza⟩ := hz
          refine ⟨z, hza, fun y => ⟨fun hy => ?_, ?_⟩⟩
          · rcases h2 b hb y a z hy hba hz with h | h | h
            · exact Or.inl h
            · exact absurd h.symm hza
            · exact Or.inr h
          · rintro (rfl | rfl)
            · exact hba
            · exact hz
        · push Not at hz
          exact (no_end hB b a hba (fun z h => hz z h) fun v hv => h2 v (hb.trans hv)).elim
      · push Not at hsing
        have hone : ∀ u, G.Reachable r u → u = r := fun u hu =>
          reach_closed (fun u => u = r) (by rintro x y rfl hxy; exact absurd hxy (hsing y)) rfl hu
        refine ⟨id, fun u hu => hu, fun u v _ _ h => h, fun u v hu hv => ?_⟩
        rw [hone u hu, hone v hv]
        exact ⟨fun h => absurd rfl h.ne, fun h => absurd rfl h.1⟩
  -- put the maps together
  choose φ hφ using piece
  let rep : V → V := fun v => (G.connectedComponentMk v).out
  have hrep : ∀ v, G.Reachable (rep v) v := fun v =>
    ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))
  have hrep' : ∀ u v, G.Reachable u v → rep u = rep v := fun u v h => by
    simp only [rep]; rw [ConnectedComponent.sound h]
  let F : V → V := fun v => φ (rep v) v
  have hF : ∀ v, G.Reachable v (F v) := fun v =>
    (hrep v).symm.trans ((hφ (rep v)).1 v (hrep v))
  have hinj : Function.Injective F := by
    intro u v huv
    have hr : G.Reachable u v := (hF u).trans (by rw [huv]; exact (hF v).symm)
    simp only [F] at huv
    rw [hrep' u v hr] at huv
    exact (hφ (rep v)).2.1 u v ((hrep v).trans hr.symm) (hrep v) huv
  refine ⟨⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp hinj), ?_⟩⟩
  intro u v
  change (two G).Adj (F u) (F v) ↔ G.Adj u v
  by_cases hr : G.Reachable u v
  · have := (hφ (rep v)).2.2 u v ((hrep v).trans hr.symm) (hrep v)
    rw [this]
    simp only [F]
    rw [hrep' u v hr]
  · constructor
    · intro h
      exact absurd ((hF u).trans ((two_reach h.reachable).trans (hF v).symm)) hr
    · intro h
      exact absurd h.reachable hr

#print axioms tst2020_p4
