import Mathlib

open Finset

/-- A placed rectangle: it covers the unit cells (a, b) with x ≤ a < x + w and y ≤ b < y + h. -/
@[ext] structure Tile where
  x : ℕ
  y : ℕ
  w : ℕ
  h : ℕ

/-- The cell (a, b) lies in the tile. -/
def Tile.Has (t : Tile) (a b : ℕ) : Prop := t.x ≤ a ∧ a < t.x + t.w ∧ t.y ≤ b ∧ b < t.y + t.h

/-- Tile number k has area 2^k, no cell is covered twice, and the covered cells are exactly those
of the 2^m × 2^n rectangle without the corner cell (0, 0). -/
def Tiling (m n : ℕ) {N : ℕ} (T : Fin N → Tile) : Prop :=
  (∀ k, (T k).w * (T k).h = 2 ^ (k : ℕ)) ∧
  (∀ a b, (∃ k, (T k).Has a b) ↔ a < 2 ^ m ∧ b < 2 ^ n ∧ ¬ (a = 0 ∧ b = 0)) ∧
  ∀ i j a b, (T i).Has a b → (T j).Has a b → i = j

/-- Powers of 2 with sum -1 modulo 2^n are at least n in number. -/
lemma many_powers : ∀ n : ℕ, ∀ M : Multiset ℕ, 2 ^ n ∣ (M.map fun e => 2 ^ e).sum + 1 →
    n ≤ Multiset.card M := by
  intro n
  induction n with
  | zero => intro M _; exact Nat.zero_le _
  | succ n ih =>
    intro M hM
    let A := M.filter fun e => e = 0
    let B := M.filter fun e => ¬ e = 0
    have hAB : A + B = M := Multiset.filter_add_not _ _
    have hA : A.map (fun e => 2 ^ e) = Multiset.replicate (Multiset.card A) 1 := by
      rw [Multiset.eq_replicate]
      refine ⟨Multiset.card_map _ _, fun b hb => ?_⟩
      obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hb
      rw [(Multiset.mem_filter.mp he).2, pow_zero]
    have hB : (B.map fun e => 2 ^ e).sum = 2 * ((B.map fun e => e - 1).map fun e => 2 ^ e).sum := by
      rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
      congr 1
      refine Multiset.map_congr rfl fun e he => ?_
      have := (Multiset.mem_filter.mp he).2
      simp only [Function.comp]
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hsum : (M.map fun e => 2 ^ e).sum =
        Multiset.card A + 2 * ((B.map fun e => e - 1).map fun e => 2 ^ e).sum := by
      conv_lhs => rw [← hAB]
      rw [Multiset.map_add, Multiset.sum_add, hB, hA, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hcard : Multiset.card M = Multiset.card A + Multiset.card B := by
      conv_lhs => rw [← hAB]
      exact Multiset.card_add _ _
    rw [hsum] at hM
    have h2 : 2 ∣ Multiset.card A + 2 * ((B.map fun e => e - 1).map fun e => 2 ^ e).sum + 1 :=
      (dvd_pow_self 2 (by omega)).trans hM
    obtain ⟨u, hu⟩ : ∃ u, Multiset.card A = 2 * u + 1 := ⟨(Multiset.card A - 1) / 2, by omega⟩
    have h3 := ih (B.map (fun e => e - 1) + Multiset.replicate u 0) (by
      rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
        pow_zero, smul_eq_mul, mul_one]
      have h4 : 2 * 2 ^ n ∣ 2 * (((B.map fun e => e - 1).map fun e => 2 ^ e).sum + u + 1) := by
        rw [← pow_succ']
        convert hM using 1
        rw [hu]; ring
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) h4)
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate] at h3
    omega

section
variable {m n N : ℕ} {T : Fin N → Tile}

lemma Tiling.pos (hT : Tiling m n T) (k : Fin N) : 0 < (T k).w ∧ 0 < (T k).h := by
  have h := hT.1 k
  have : 0 < (T k).w * (T k).h := by rw [h]; exact Nat.pow_pos (by omega)
  exact ⟨Nat.pos_of_mul_pos_right this, Nat.pos_of_mul_pos_left this⟩

lemma Tiling.inside (hT : Tiling m n T) (k : Fin N) :
    (T k).x + (T k).w ≤ 2 ^ m ∧ (T k).y + (T k).h ≤ 2 ^ n ∧ ¬ ((T k).x = 0 ∧ (T k).y = 0) := by
  obtain ⟨hw, hh⟩ := hT.pos k
  have h1 := (hT.2.1 ((T k).x + (T k).w - 1) ((T k).y + (T k).h - 1)).mp
    ⟨k, by omega, by omega, by omega, by omega⟩
  have h2 := (hT.2.1 (T k).x (T k).y).mp ⟨k, le_rfl, by omega, le_rfl, by omega⟩
  exact ⟨by omega, by omega, h2.2.2⟩

/-- At least n tiles touch the left column. -/
lemma Tiling.left (hT : Tiling m n T) : n ≤ #(univ.filter fun k => (T k).x = 0) := by
  classical
  have hpow : ∀ k, ∃ e, (T k).h = 2 ^ e := fun k => by
    obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ (hT.1 k))
    exact ⟨e, he⟩
  choose e he using hpow
  have hcover : (univ.filter fun k => (T k).x = 0).biUnion
      (fun k => Ico (T k).y ((T k).y + (T k).h)) = Ico 1 (2 ^ n) := by
    ext b
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_Ico]
    constructor
    · rintro ⟨k, hk, h1, h2⟩
      have := (hT.2.1 0 b).mp ⟨k, by omega, by have := (hT.pos k).1; omega, h1, h2⟩
      omega
    · rintro ⟨h1, h2⟩
      obtain ⟨k, a1, a2, a3, a4⟩ := (hT.2.1 0 b).mpr
        ⟨Nat.pow_pos (by omega), h2, by omega⟩
      exact ⟨k, by omega, a3, a4⟩
  have hsum : ∑ k ∈ univ.filter (fun k => (T k).x = 0), 2 ^ e k = 2 ^ n - 1 := by
    have h1 := congrArg card hcover
    rw [card_biUnion, Nat.card_Ico] at h1
    · rw [← h1]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.card_Ico, ← he]; omega
    · intro i hi j hj hij
      rw [Function.onFun, disjoint_left]
      intro b hb hb'
      have hi := (mem_filter.mp hi).2
      have hj := (mem_filter.mp hj).2
      rw [mem_Ico] at hb hb'
      exact hij (hT.2.2 i j 0 b ⟨by omega, by have := (hT.pos i).1; omega, hb.1, hb.2⟩
        ⟨by omega, by have := (hT.pos j).1; omega, hb'.1, hb'.2⟩)
  have h := many_powers n ((univ.filter fun k => (T k).x = 0).val.map e) (by
    rw [Multiset.map_map]
    change 2 ^ n ∣ ∑ k ∈ univ.filter (fun k => (T k).x = 0), 2 ^ e k + 1
    rw [hsum, Nat.sub_add_cancel Nat.one_le_two_pow])
  rwa [Multiset.card_map] at h

/-- At most m tiles touch the top row. -/
lemma Tiling.top (hT : Tiling m n T) (hN : N = m + n) :
    #(univ.filter fun k => (T k).y = 0) ≤ m := by
  classical
  have h1 := hT.left
  have h2 : Disjoint (univ.filter fun k => (T k).x = 0) (univ.filter fun k => (T k).y = 0) := by
    rw [disjoint_filter]
    intro k _ a b
    exact (hT.inside k).2.2 ⟨a, b⟩
  have h3 := card_le_univ ((univ.filter fun k => (T k).x = 0) ∪ (univ.filter fun k => (T k).y = 0))
  rw [card_union_of_disjoint h2, Fintype.card_fin] at h3
  omega
end

/-- Exchange rows and columns. -/
def Tile.flip (t : Tile) : Tile := ⟨t.y, t.x, t.h, t.w⟩

lemma Tiling.flip {m n N : ℕ} {T : Fin N → Tile} (hT : Tiling m n T) :
    Tiling n m fun k => (T k).flip := by
  have hh : ∀ (t : Tile) a b, t.flip.Has a b ↔ t.Has b a := fun t a b => by
    simp only [Tile.Has, Tile.flip]; tauto
  refine ⟨fun k => by rw [← hT.1 k]; exact mul_comm _ _, fun a b => ?_, fun i j a b h1 h2 => ?_⟩
  · simp only [hh]; rw [hT.2.1]; tauto
  · rw [hh] at h1 h2; exact hT.2.2 i j b a h1 h2

/-- Take out the last tile and slide the tiles behind it to the left. -/
def slide {N : ℕ} (T : Fin (N + 1) → Tile) : Fin N → Tile := fun k =>
  if (T k.castSucc).x < (T (Fin.last N)).x then T k.castSucc
  else { T k.castSucc with x := (T k.castSucc).x - (T (Fin.last N)).w }

/-- Where the big tile can have been: after the missing cell or after a tile of the top row. -/
def places {N : ℕ} (T : Fin N → Tile) : Finset ℕ :=
  insert 1 ((univ.filter fun k => (T k).y = 0).image fun k => (T k).x + (T k).w)

section
variable {m n N : ℕ} {T : Fin (N + 1) → Tile}

/-- What is known about a big tile of full height. -/
lemma big (hN : N = m + n) (hT : Tiling (m + 1) n T) (hB : (T (Fin.last N)).h = 2 ^ n) :
    (T (Fin.last N)).w = 2 ^ m ∧ (T (Fin.last N)).y = 0 ∧ 1 ≤ (T (Fin.last N)).x ∧
      (T (Fin.last N)).x ≤ 2 ^ m := by
  have h1 := hT.1 (Fin.last N)
  have h2 := hT.inside (Fin.last N)
  have h0 : (2:ℕ) ^ N = 2 ^ m * 2 ^ n := by rw [hN, pow_add]
  rw [hB, Fin.val_last, h0] at h1
  have h3 := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h1
  rw [hB, h3, pow_succ] at h2
  exact ⟨h3, by omega, by omega, by omega⟩

/-- Every other tile is completely to the left or completely to the right of it. -/
lemma sides (hN : N = m + n) (hT : Tiling (m + 1) n T) (hB : (T (Fin.last N)).h = 2 ^ n) (k : Fin N) :
    (T k.castSucc).x + (T k.castSucc).w ≤ (T (Fin.last N)).x ∨
      (T (Fin.last N)).x + (T (Fin.last N)).w ≤ (T k.castSucc).x := by
  obtain ⟨b1, b2, b3, b4⟩ := big hN hT hB
  by_contra h
  push Not at h
  have hp := hT.pos k.castSucc
  have hp' := hT.pos (Fin.last N)
  have hi := hT.inside k.castSucc
  have := hT.2.2 k.castSucc (Fin.last N) (max (T k.castSucc).x (T (Fin.last N)).x) (T k.castSucc).y
    ⟨by omega, by omega, le_rfl, by omega⟩ ⟨by omega, by omega, by omega, by rw [hB]; omega⟩
  exact absurd this (Fin.castSucc_lt_last k).ne

lemma slide_has (hN : N = m + n) (hT : Tiling (m + 1) n T) (hB : (T (Fin.last N)).h = 2 ^ n)
    (k : Fin N) (a b : ℕ) : (slide T k).Has a b ↔ (T k.castSucc).Has
      (if a < (T (Fin.last N)).x then a else a + (T (Fin.last N)).w) b := by
  have hs := sides hN hT hB k
  have hp := hT.pos k.castSucc
  unfold slide
  by_cases h : (T k.castSucc).x < (T (Fin.last N)).x
  · rw [ite_eq_left h]
    unfold Tile.Has
    split_ifs <;> omega
  · rw [ite_eq_right h]
    unfold Tile.Has
    simp only
    split_ifs <;> omega

lemma slide_tiling (hN : N = m + n) (hT : Tiling (m + 1) n T) (hB : (T (Fin.last N)).h = 2 ^ n) :
    Tiling m n (slide T) := by
  obtain ⟨b1, b2, b3, b4⟩ := big hN hT hB
  refine ⟨fun k => ?_, fun a b => ?_, fun i j a b h1 h2 => ?_⟩
  · have := hT.1 k.castSucc
    unfold slide
    split_ifs <;> exact this
  · simp only [slide_has hN hT hB]
    set a' := if a < (T (Fin.last N)).x then a else a + (T (Fin.last N)).w with ha'
    have h1 : (∃ k : Fin N, (T k.castSucc).Has a' b) ↔ ∃ k, (T k).Has a' b := by
      constructor
      · rintro ⟨k, hk⟩; exact ⟨_, hk⟩
      · rintro ⟨k, hk⟩
        induction k using Fin.lastCases with
        | last =>
          exfalso
          unfold Tile.Has at hk
          split_ifs at ha' <;> omega
        | cast k => exact ⟨k, hk⟩
    rw [h1, hT.2.1, pow_succ]
    split_ifs at ha' <;> omega
  · rw [slide_has hN hT hB] at h1 h2
    exact Fin.castSucc_injective _ (hT.2.2 _ _ _ _ h1 h2)

lemma place_mem (hN : N = m + n) (hT : Tiling (m + 1) n T) (hB : (T (Fin.last N)).h = 2 ^ n) :
    (T (Fin.last N)).x ∈ places (slide T) := by
  obtain ⟨b1, b2, b3, b4⟩ := big hN hT hB
  unfold places
  by_cases h1 : (T (Fin.last N)).x = 1
  · rw [h1]; exact mem_insert_self _ _
  · refine mem_insert_of_mem ?_
    have hp : 0 < 2 ^ n := Nat.pow_pos (by omega)
    obtain ⟨k, hk⟩ := (hT.2.1 ((T (Fin.last N)).x - 1) 0).mpr
      ⟨by rw [pow_succ]; omega, hp, by omega⟩
    induction k using Fin.lastCases with
    | last => unfold Tile.Has at hk; omega
    | cast k =>
      unfold Tile.Has at hk
      have hs := sides hN hT hB k
      have hlt : (T k.castSucc).x < (T (Fin.last N)).x := by omega
      have e : slide T k = T k.castSucc := by unfold slide; exact ite_eq_left hlt
      refine mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [e]; omega
      · rw [e]; omega

lemma slide_inj {T' : Fin (N + 1) → Tile} (hN : N = m + n) (hT : Tiling (m + 1) n T)
    (hB : (T (Fin.last N)).h = 2 ^ n) (hT' : Tiling (m + 1) n T') (hB' : (T' (Fin.last N)).h = 2 ^ n)
    (h1 : slide T = slide T') (h2 : (T (Fin.last N)).x = (T' (Fin.last N)).x) : T = T' := by
  obtain ⟨b1, b2, b3, b4⟩ := big hN hT hB
  obtain ⟨c1, c2, c3, c4⟩ := big hN hT' hB'
  funext k
  induction k using Fin.lastCases with
  | last => exact Tile.ext h2 (b2.trans c2.symm) (b1.trans c1.symm) (hB.trans hB'.symm)
  | cast k =>
    have h := congrFun h1 k
    have s1 := sides hN hT hB k
    have s2 := sides hN hT' hB' k
    have p1 := hT.pos k.castSucc
    have p2 := hT'.pos k.castSucc
    unfold slide at h
    by_cases h3 : (T k.castSucc).x < (T (Fin.last N)).x <;>
      by_cases h4 : (T' k.castSucc).x < (T' (Fin.last N)).x
    · rwa [ite_eq_left h3, ite_eq_left h4] at h
    · rw [ite_eq_left h3, ite_eq_right h4] at h
      have := congrArg Tile.x h
      simp only at this; omega
    · rw [ite_eq_right h3, ite_eq_left h4] at h
      have := congrArg Tile.x h
      simp only at this; omega
    · rw [ite_eq_right h3, ite_eq_right h4] at h
      have e1 := congrArg Tile.x h
      have e2 := congrArg Tile.y h
      have e3 := congrArg Tile.w h
      have e4 := congrArg Tile.h h
      simp only at e1 e2 e3 e4
      exact Tile.ext (by omega) e2 e3 e4
end

/-- At most (m + 1) F tilings have a biggest tile of full height. -/
lemma full_height (m n N : ℕ) (hN : N = m + n)
    (hfin : {T : Fin N → Tile | Tiling m n T}.Finite) :
    {T : Fin (N + 1) → Tile | Tiling (m + 1) n T ∧ (T (Fin.last N)).h = 2 ^ n}.Finite ∧
    {T : Fin (N + 1) → Tile | Tiling (m + 1) n T ∧ (T (Fin.last N)).h = 2 ^ n}.ncard ≤
      (m + 1) * {T : Fin N → Tile | Tiling m n T}.ncard := by
  classical
  let A := hfin.toFinset
  let S : Finset (Σ _ : Fin N → Tile, ℕ) := A.sigma fun T => places T
  have hmaps : Set.MapsTo (fun T : Fin (N + 1) → Tile => (⟨slide T, (T (Fin.last N)).x⟩ : Σ _, ℕ))
      {T : Fin (N + 1) → Tile | Tiling (m + 1) n T ∧ (T (Fin.last N)).h = 2 ^ n} S := by
    rintro T ⟨h1, h2⟩
    rw [mem_coe, mem_sigma]
    exact ⟨hfin.mem_toFinset.mpr (slide_tiling hN h1 h2), place_mem hN h1 h2⟩
  have hinj : Set.InjOn (fun T : Fin (N + 1) → Tile => (⟨slide T, (T (Fin.last N)).x⟩ : Σ _, ℕ))
      {T : Fin (N + 1) → Tile | Tiling (m + 1) n T ∧ (T (Fin.last N)).h = 2 ^ n} := by
    rintro T ⟨h1, h2⟩ T' ⟨h3, h4⟩ e
    simp only [Sigma.mk.injEq, heq_eq_eq] at e
    exact slide_inj hN h1 h2 h3 h4 e.1 e.2
  refine ⟨Set.Finite.of_injOn hmaps hinj (finite_toSet S), ?_⟩
  refine (Set.ncard_le_ncard_of_injOn _ hmaps hinj (finite_toSet S)).trans ?_
  rw [Set.ncard_coe_finset, card_sigma, Set.ncard_eq_toFinset_card _ hfin, mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun T hT => ?_
  have hT := hfin.mem_toFinset.mp hT
  refine (card_insert_le _ _).trans ?_
  exact Nat.succ_le_succ (card_image_le.trans (hT.top hN))

/-- The same for all m: for m = 0 there is no such tiling. -/
lemma full_height' (m n N : ℕ) (hN : N + 1 = m + n) (F : ℕ)
    (h : ∀ m', m = m' + 1 → {T : Fin N → Tile | Tiling m' n T}.Finite ∧
      {T : Fin N → Tile | Tiling m' n T}.ncard ≤ F) :
    {T : Fin (N + 1) → Tile | Tiling m n T ∧ (T (Fin.last N)).h = 2 ^ n}.Finite ∧
    {T : Fin (N + 1) → Tile | Tiling m n T ∧ (T (Fin.last N)).h = 2 ^ n}.ncard ≤ m * F := by
  rcases m with _ | m
  · have : {T : Fin (N + 1) → Tile | Tiling 0 n T ∧ (T (Fin.last N)).h = 2 ^ n} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro T ⟨h1, h2⟩
      have h3 := h1.inside (Fin.last N)
      have h4 := h1.pos (Fin.last N)
      rw [h2, pow_zero] at h3
      omega
    rw [this]; simp
  · obtain ⟨h1, h2⟩ := h m rfl
    obtain ⟨h3, h4⟩ := full_height m n N (by omega) h1
    exact ⟨h3, h4.trans (Nat.mul_le_mul_left _ h2)⟩

lemma count : ∀ N m n : ℕ, N = m + n → {T : Fin N → Tile | Tiling m n T}.Finite ∧
    {T : Fin N → Tile | Tiling m n T}.ncard ≤ N.factorial := by
  intro N
  induction N with
  | zero =>
    intro m n _
    refine ⟨Set.toFinite _, ?_⟩
    rw [Nat.factorial_zero]
    exact Set.ncard_le_one_of_subsingleton _
  | succ N ih =>
    intro m n hN
    obtain ⟨a1, a2⟩ := full_height' m n N hN N.factorial fun m' hm => ih m' n (by omega)
    obtain ⟨b1, b2⟩ := full_height' n m N (by omega) N.factorial fun n' hn => ih n' m (by omega)
    let W := {T : Fin (N + 1) → Tile | Tiling m n T ∧ (T (Fin.last N)).w = 2 ^ m}
    have hmaps : Set.MapsTo (fun (T : Fin (N + 1) → Tile) k => (T k).flip) W
        {T : Fin (N + 1) → Tile | Tiling n m T ∧ (T (Fin.last N)).h = 2 ^ m} :=
      fun T hT => ⟨hT.1.flip, hT.2⟩
    have hinj : Set.InjOn (fun (T : Fin (N + 1) → Tile) k => (T k).flip) W := by
      intro T _ T' _ e
      funext k
      have := congrFun e k
      simp only [Tile.flip, Tile.mk.injEq] at this
      exact Tile.ext this.2.1 this.1 this.2.2.2 this.2.2.1
    have c1 : W.Finite := Set.Finite.of_injOn hmaps hinj b1
    have c2 : W.ncard ≤ n * N.factorial := (Set.ncard_le_ncard_of_injOn _ hmaps hinj b1).trans b2
    have hsub : {T : Fin (N + 1) → Tile | Tiling m n T} ⊆
        {T : Fin (N + 1) → Tile | Tiling m n T ∧ (T (Fin.last N)).h = 2 ^ n} ∪ W := by
      intro T hT
      have hT : Tiling m n T := hT
      have h1 := hT.1 (Fin.last N)
      rw [Fin.val_last] at h1
      obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ h1)
      obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ h1)
      have h2 := hT.inside (Fin.last N)
      rw [ha, hb, ← pow_add] at h1
      have h3 := Nat.pow_right_injective le_rfl h1
      rw [ha, hb] at h2
      have h4 : a ≤ m := (Nat.pow_le_pow_iff_right (by omega)).mp (by omega : 2 ^ a ≤ 2 ^ m)
      have h5 : b ≤ n := (Nat.pow_le_pow_iff_right (by omega)).mp (by omega : 2 ^ b ≤ 2 ^ n)
      by_cases h : b = n
      · left; exact ⟨hT, by rw [hb, h]⟩
      · right; exact ⟨hT, by rw [ha, show a = m by omega]⟩
    refine ⟨(a1.union c1).subset hsub, ?_⟩
    refine (Set.ncard_le_ncard hsub (a1.union c1)).trans ((Set.ncard_union_le _ _).trans ?_)
    have h0 : (N + 1).factorial = m * N.factorial + n * N.factorial := by
      rw [Nat.factorial_succ, hN, add_mul]
    rw [h0]
    exact add_le_add a2 c2

/-- USA TST 2009 Problem 1. The region is the rectangle of 2^m × 2^n unit cells (a, b) with
a < 2^m and b < 2^n, without the corner cell (0, 0). A way to do it is a choice of m + n placed
rectangles with integer sides, tile k with area 2^k for k = 0, …, m + n - 1, that cover every cell of
the region exactly once and nothing else (`Tiling`). There are at most (m + n)! ways.
Reading: the tiles stand on the unit grid, may be placed with either side horizontal, and two ways
are different when some tile covers different cells. -/
theorem tst2009_p1 (m n : ℕ) (_hm : 0 < m) (_hn : 0 < n) :
    {T : Fin (m + n) → Tile | Tiling m n T}.Finite ∧
      {T : Fin (m + n) → Tile | Tiling m n T}.ncard ≤ (m + n).factorial :=
  count (m + n) m n rfl

#print axioms tst2009_p1
