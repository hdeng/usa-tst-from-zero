import Mathlib

open Finset

/-- The numbers written in the cells. -/
abbrev Grid : Type := ℤ → ℤ → ℝ

/-- Every rectangle of size m × n or n × m has sum 0. -/
def Allowed (m n : ℕ) (g : Grid) : Prop :=
  (∀ x y : ℤ, ∑ i ∈ range m, ∑ j ∈ range n, g (x + i) (y + j) = 0) ∧
    (∀ x y : ℤ, ∑ i ∈ range n, ∑ j ∈ range m, g (x + i) (y + j) = 0)

/-- A way of asking: the answers so far decide the next cell. `answers ask g t` is the list of the
first t answers when the secret grid is g. -/
def answers (ask : List ℝ → ℤ × ℤ) (g : Grid) : ℕ → List ℝ
  | 0 => []
  | t + 1 => answers ask g t ++ [g (ask (answers ask g t)).1 (ask (answers ask g t)).2]

/-- After t answers only one allowed grid fits, so Freyja can deduce every cell. -/
def Known (m n : ℕ) (ask : List ℝ → ℤ × ℤ) (g : Grid) (t : ℕ) : Prop :=
  ∀ g' : Grid, Allowed m n g' → answers ask g' t = answers ask g t → g' = g

/-- Freyja has a way of asking that wins after at most q questions against every grid. -/
def CanWin (m n q : ℕ) : Prop :=
  ∃ ask : List ℝ → ℤ × ℤ, ∀ g : Grid, Allowed m n g → ∃ t ≤ q, Known m n ask g t

lemma allowed_zero (m n : ℕ) : Allowed m n (fun _ _ => 0) := by constructor <;> simp

/-- If g is 0 in all cells that are asked when all answers are 0, then all answers are 0. -/
lemma answers_zero (ask : List ℝ → ℤ × ℤ) (g : Grid) (q : ℕ)
    (h : ∀ t < q, g (ask (answers ask (fun _ _ => 0) t)).1 (ask (answers ask (fun _ _ => 0) t)).2 = 0) :
    answers ask g q = answers ask (fun _ _ => 0) q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have := ih fun t ht => h t (by omega)
    rw [answers, answers, this, h q (by omega)]

/-! ### Patterns -/

/-- The row pattern: 1 at the numbers a mod m, -1 at the multiples of m. -/
noncomputable def pat (m : ℕ) (a x : ℤ) : ℝ :=
  (if x % m = a % m then 1 else 0) - (if x % m = 0 % m then 1 else 0)

lemma window_one (m : ℕ) (hm : 0 < m) (a x : ℤ) :
    ∑ i ∈ range m, (if (x + (i : ℕ)) % (m : ℤ) = a % m then (1 : ℝ) else 0) = 1 := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have r0 := Int.emod_nonneg (a - x) hm'.ne'
  have r1 := Int.emod_lt_of_pos (a - x) hm'
  rw [sum_eq_single ((a - x) % m).toNat]
  · rw [ite_eq_left]
    rw [Int.toNat_of_nonneg r0, Int.add_emod_emod]
    congr 1; ring
  · intro i hi hne
    rw [mem_range] at hi
    rw [ite_eq_right]
    intro h
    apply hne
    have h1 : (i : ℤ) % m = (a - x) % m := by
      have := Int.ModEq.sub_right x (show (x + i) ≡ a [ZMOD m] from h)
      rwa [add_sub_cancel_left] at this
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
    omega
  · intro h
    rw [mem_range] at h; omega

lemma window_pat (m : ℕ) (hm : 0 < m) (a x : ℤ) : ∑ i ∈ range m, pat m a (x + (i : ℕ)) = 0 := by
  unfold pat
  rw [sum_sub_distrib, window_one m hm a x, window_one m hm 0 x, sub_self]

lemma window_mul (d k : ℕ) (hd : 0 < d) (a x : ℤ) :
    ∑ i ∈ range (d * k), pat d a (x + (i : ℕ)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, zero_add, ← window_pat d hd a (x + (d * k : ℕ))]
    refine sum_congr rfl fun i _ => ?_
    congr 1; push_cast; ring

/-- With a common factor d > 1 a pattern can hide in any single row. -/
lemma allowed_row (m n d : ℕ) (hd : 0 < d) (hm : d ∣ m) (hn : d ∣ n) (Y : ℤ) :
    Allowed m n (fun x y => if y = Y then pat d 1 x else 0) := by
  have key : ∀ w t : ℕ, d ∣ w → ∀ x y : ℤ,
      ∑ i ∈ range w, ∑ j ∈ range t, (if y + (j : ℕ) = Y then pat d 1 (x + (i : ℕ)) else 0) = 0 := by
    rintro w t ⟨k, rfl⟩ x y
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    by_cases h : y + (j : ℕ) = Y
    · simp only [h, ite_true]; exact window_mul d k hd 1 x
    · simp only [h, ite_false, sum_const_zero]
  exact ⟨key m n hm, key n m hn⟩

/-! ### The two families -/

/-- Every m neighbors in a line add to 0. -/
def Fam (m : ℕ) (g : Grid) : Prop :=
  (∀ x y : ℤ, ∑ i ∈ range m, g (x + (i : ℕ)) y = 0) ∧ ∀ x y : ℤ, ∑ j ∈ range m, g x (y + (j : ℕ)) = 0

lemma line_periodic (m : ℕ) (f : ℤ → ℝ) (h : ∀ x, ∑ i ∈ range m, f (x + (i : ℕ)) = 0) :
    Function.Periodic f (m : ℤ) := by
  intro x
  have h1 := sum_range_succ (fun i : ℕ => f (x + (i : ℕ))) m
  have h2 := sum_range_succ' (fun i : ℕ => f (x + (i : ℕ))) m
  rw [h x, zero_add] at h1
  have h3 : ∑ i ∈ range m, f (x + ((i + 1 : ℕ) : ℤ)) = 0 := by
    rw [← h (x + 1)]
    refine sum_congr rfl fun i _ => ?_
    congr 1; push_cast; ring
  rw [h1, h3, zero_add] at h2
  simpa using h2

/-- Two coprime periods and zero sums force the zero line. -/
lemma line_zero (m n : ℕ) (hm : 0 < m) (hc : Nat.Coprime m n) (f : ℤ → ℝ)
    (h1 : ∀ x, ∑ i ∈ range m, f (x + (i : ℕ)) = 0) (h2 : Function.Periodic f (n : ℤ)) :
    ∀ x, f x = 0 := by
  have p1 := line_periodic m f h1
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hc
  have p : Function.Periodic f 1 := by
    have := (p1.int_mul u).add_period (h2.int_mul v)
    simp only [Int.cast_id] at this
    rwa [huv] at this
  have hconst : ∀ x, f x = f 0 := by
    intro x
    have := p.int_mul x 0
    simpa using this
  have := h1 0
  simp only [hconst (0 + _), sum_const, card_range, nsmul_eq_mul] at this
  intro x
  rw [hconst x]
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (Nat.cast_eq_zero.mp h) (by omega)
  · exact h

lemma fam_zero (m n : ℕ) (hm : 0 < m) (hc : Nat.Coprime m n) (g : Grid) (h1 : Fam m g)
    (h2 : Fam n g) : ∀ x y, g x y = 0 := fun x y =>
  line_zero m n hm hc (fun x => g x y) (fun x => h1.1 x y)
    (line_periodic n (fun x => g x y) fun x => h2.1 x y) x

lemma fam_allowed (m n : ℕ) (g : Grid) (h : Fam m g) : Allowed m n g := by
  constructor
  · intro x y
    rw [sum_comm]
    exact sum_eq_zero fun j _ => h.1 _ _
  · intro x y
    exact sum_eq_zero fun j _ => h.2 _ _

lemma allowed_symm {m n : ℕ} {g : Grid} (h : Allowed m n g) : Allowed n m g := ⟨h.2, h.1⟩

lemma allowed_add {m n : ℕ} {g g' : Grid} (h : Allowed m n g) (h' : Allowed m n g') :
    Allowed m n (fun x y => g x y + g' x y) := by
  constructor <;> intro x y <;> simp only [sum_add_distrib]
  · rw [h.1, h'.1, add_zero]
  · rw [h.2, h'.2, add_zero]

lemma allowed_sub {m n : ℕ} {g g' : Grid} (h : Allowed m n g) (h' : Allowed m n g') :
    Allowed m n (fun x y => g x y - g' x y) := by
  constructor <;> intro x y <;> simp only [sum_sub_distrib]
  · rw [h.1, h'.1, sub_zero]
  · rw [h.2, h'.2, sub_zero]

/-- The grid of the family with free numbers a. -/
noncomputable def famGrid (m : ℕ) (a : Fin (m - 1) × Fin (m - 1) → ℝ) : Grid := fun x y =>
  ∑ p, a p * (pat m ((p.1 : ℕ) + 1) x * pat m ((p.2 : ℕ) + 1) y)

lemma famGrid_fam (m : ℕ) (hm : 0 < m) (a) : Fam m (famGrid m a) := by
  constructor <;> intro x y <;> unfold famGrid <;> rw [sum_comm] <;> refine sum_eq_zero fun p _ => ?_
  · rw [← mul_sum, ← sum_mul, window_pat m hm, zero_mul, mul_zero]
  · rw [← mul_sum, ← mul_sum, window_pat m hm, mul_zero, mul_zero]

lemma pat_eval (m : ℕ) (i j : Fin (m - 1)) :
    pat m ((i : ℕ) + 1) ((j : ℕ) + 1) = if i = j then 1 else 0 := by
  have hi := i.2
  have hj := j.2
  unfold pat
  rw [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (j : ℕ) + 1) (by omega),
    Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (i : ℕ) + 1) (by omega), Int.zero_emod,
    ite_eq_right (by omega : ¬ ((j : ℕ) : ℤ) + 1 = 0), sub_zero]
  congr 1
  rw [Fin.ext_iff, eq_iff_iff]; omega

lemma famGrid_eval (m : ℕ) (a) (i j : Fin (m - 1)) :
    famGrid m a ((i : ℕ) + 1) ((j : ℕ) + 1) = a (i, j) := by
  unfold famGrid
  rw [sum_eq_single (i, j)]
  · rw [pat_eval, pat_eval]; simp
  · rintro ⟨p, q⟩ _ hne
    rw [pat_eval, pat_eval]
    by_cases h : p = i
    · have : q ≠ j := fun h' => hne (by rw [h, h'])
      simp [this]
    · simp [h]
  · intro h; exact absurd (mem_univ _) h

/-- Too few zero answers leave a second allowed grid. -/
lemma second_grid (m n q : ℕ) (hm : 0 < m) (hn : 0 < n) (hc : Nat.Coprime m n)
    (hq : q < (m - 1) ^ 2 + (n - 1) ^ 2) (cell : ℕ → ℤ × ℤ) :
    ∃ g : Grid, Allowed m n g ∧ g ≠ (fun _ _ => 0) ∧ ∀ t < q, g (cell t).1 (cell t).2 = 0 := by
  let L : ((Fin (m - 1) × Fin (m - 1) → ℝ) × (Fin (n - 1) × Fin (n - 1) → ℝ)) →ₗ[ℝ] (Fin q → ℝ) :=
    { toFun := fun a t => famGrid m a.1 (cell t).1 (cell t).2 + famGrid n a.2 (cell t).1 (cell t).2
      map_add' := by
        intro a b; ext t
        simp only [famGrid, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
        ring
      map_smul' := by
        intro r a; ext t
        simp only [famGrid, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
          ← mul_sum, RingHom.id_apply]
        ring }
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [← sq, ← sq]; exact hq
  obtain ⟨a, ha, hne⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨fun x y => famGrid m a.1 x y + famGrid n a.2 x y,
    allowed_add (fam_allowed m n _ (famGrid_fam m hm _))
      (allowed_symm (fam_allowed n m _ (famGrid_fam n hn _))), ?_, ?_⟩
  · intro h0
    apply hne
    have e : ∀ x y, famGrid m a.1 x y = - famGrid n a.2 x y := fun x y => by
      have := congrFun (congrFun h0 x) y
      beta_reduce at this; linarith
    have fm := famGrid_fam m hm a.1
    have fn := famGrid_fam n hn a.2
    have fm' : Fam n (famGrid m a.1) := by
      constructor <;> intro x y <;> simp only [e, sum_neg_distrib]
      · rw [fn.1, neg_zero]
      · rw [fn.2, neg_zero]
    have z := fam_zero m n hm hc _ fm fm'
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · rw [← famGrid_eval m a.1 p.1 p.2, z]; rfl
    · rw [← famGrid_eval n a.2 p.1 p.2]
      have := e ((p.1 : ℕ) + 1) ((p.2 : ℕ) + 1)
      rw [z] at this
      change _ = (0 : ℝ)
      linarith
  · intro t ht
    exact congrFun (LinearMap.mem_ker.mp ha) ⟨t, ht⟩

/-! ### The questions that are enough -/

/-- A row of at least p + q - 1 values with two coprime periods p and q is constant. -/
lemma two_periods : ∀ s p q N : ℕ, p + q = s → 0 < p → 0 < q → Nat.Coprime p q → p + q ≤ N + 1 →
    ∀ w : ℕ → ℝ, (∀ i, i + p < N → w (i + p) = w i) → (∀ i, i + q < N → w (i + q) = w i) →
    ∀ i < N, w i = w 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    have main : ∀ p q N : ℕ, p + q = s → 0 < p → p < q → Nat.Coprime p q → p + q ≤ N + 1 →
        ∀ w : ℕ → ℝ, (∀ i, i + p < N → w (i + p) = w i) → (∀ i, i + q < N → w (i + q) = w i) →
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

/-- If all other cells of a rectangle are 0, the last one is 0 too. -/
lemma last_cell (h : Grid) (w t : ℕ) (x y a b : ℤ)
    (hs : ∑ i ∈ range w, ∑ j ∈ range t, h (x + (i : ℕ)) (y + (j : ℕ)) = 0)
    (ha : x ≤ a ∧ a < x + w) (hb : y ≤ b ∧ b < y + t)
    (h0 : ∀ u v, x ≤ u → u < x + w → y ≤ v → v < y + t → ¬ (u = a ∧ v = b) → h u v = 0) :
    h a b = 0 := by
  rw [← hs, sum_eq_single (a - x).toNat, sum_eq_single (b - y).toNat]
  · congr 1 <;> omega
  · intro j hj hne
    rw [mem_range] at hj
    exact h0 _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro hj; rw [mem_range] at hj; omega
  · intro i hi hne
    rw [mem_range] at hi
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    exact h0 _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro hi; rw [mem_range] at hi; omega

/-- One new row r over the m + n - 2 columns X, X + 1, …. -/
lemma new_row (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hc : Nat.Coprime m n) (h : Grid)
    (hA : Allowed m n h) (X r : ℤ)
    (h1 : ∃ Y, Y ≤ r ∧ r < Y + n ∧ ∀ x y, X ≤ x → x < X + (m + n - 2) → Y ≤ y → y < Y + n →
      y ≠ r → h x y = 0)
    (h2 : ∃ Y, Y ≤ r ∧ r < Y + m ∧ ∀ x y, X ≤ x → x < X + (m + n - 2) → Y ≤ y → y < Y + m →
      y ≠ r → h x y = 0) :
    ∀ x, X ≤ x → x < X + (m + n - 2) → h x r = 0 := by
  -- block sums
  have block : ∀ w t : ℕ, (∀ x y : ℤ, ∑ i ∈ range w, ∑ j ∈ range t, h (x + (i : ℕ)) (y + (j : ℕ)) = 0) →
      (∃ Y, Y ≤ r ∧ r < Y + t ∧ ∀ x y, X ≤ x → x < X + (m + n - 2) → Y ≤ y → y < Y + t →
        y ≠ r → h x y = 0) →
      ∀ k : ℕ, (k : ℤ) + w ≤ m + n - 2 → ∑ i ∈ range w, h (X + (k + i : ℕ)) r = 0 := by
    rintro w t hs ⟨Y, y1, y2, y3⟩ k hk
    rw [← hs (X + k) Y]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [sum_eq_single (r - Y).toNat]
    · congr 1
      · push_cast; ring
      · omega
    · intro j hj hne
      rw [mem_range] at hj
      exact y3 _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro hj; rw [mem_range] at hj; omega
  let P : ℕ → ℝ := fun k => ∑ i ∈ range k, h (X + (i : ℕ)) r
  have hP : ∀ i < m + n - 1, P i = P 0 := by
    refine two_periods _ m n (m + n - 1) rfl hm hn hc (by omega) P ?_ ?_
    · intro i hi
      simp only [P]
      rw [sum_range_add, block m n hA.1 h1 i (by omega), add_zero]
    · intro i hi
      simp only [P]
      rw [sum_range_add, block n m hA.2 h2 i (by omega), add_zero]
  intro x x1 x2
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = X + k := ⟨(x - X).toNat, by omega⟩
  have e1 := hP k (by omega)
  have e2 := hP (k + 1) (by omega)
  simp only [P] at e1 e2
  rw [sum_range_succ, e1] at e2
  linarith

/-- n - 1 zero rows over m + n - 2 columns force the whole strip to be zero. -/
lemma strip (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hc : Nat.Coprime m n) (h : Grid)
    (hA : Allowed m n h) (X : ℤ)
    (h0 : ∀ x y : ℤ, X ≤ x → x < X + (m + n - 2) → 1 ≤ y → y < n → h x y = 0) :
    ∀ x y : ℤ, X ≤ x → x < X + (m + n - 2) → h x y = 0 := by
  have up : ∀ k : ℕ, ∀ x y : ℤ, X ≤ x → x < X + (m + n - 2) → 1 ≤ y → y < n + k → h x y = 0 := by
    intro k
    induction k with
    | zero => intro x y a b c d; exact h0 x y a b c (by omega)
    | succ k ih =>
      intro x y a b c d
      by_cases hy : y < n + k
      · exact ih x y a b c hy
      · refine new_row m n hm (by omega) hc h hA X y ⟨y - n + 1, by omega, by omega, ?_⟩
          ⟨y - m + 1, by omega, by omega, ?_⟩ x a b
        · intro u v a' b' c' d' e'; exact ih u v a' b' (by omega) (by omega)
        · intro u v a' b' c' d' e'; exact ih u v a' b' (by omega) (by omega)
  have down : ∀ k : ℕ, ∀ x y : ℤ, X ≤ x → x < X + (m + n - 2) → 1 - (k : ℤ) ≤ y → y < n → h x y = 0 := by
    intro k
    induction k with
    | zero => intro x y a b c d; exact h0 x y a b (by omega) d
    | succ k ih =>
      intro x y a b c d
      by_cases hy : 1 - (k : ℤ) ≤ y
      · exact ih x y a b hy d
      · refine new_row m n hm (by omega) hc h hA X y ⟨y, by omega, by omega, ?_⟩
          ⟨y, by omega, by omega, ?_⟩ x a b
        · intro u v a' b' c' d' e'; exact ih u v a' b' (by omega) (by omega)
        · intro u v a' b' c' d' e'; exact ih u v a' b' (by omega) (by omega)
  intro x y a b
  by_cases hy : 1 ≤ y
  · exact up y.toNat x y a b hy (by omega)
  · exact down (1 - y).toNat x y a b (by omega) (by omega)

/-- The two squares of questions, for m ≤ n. -/
def squares (m n : ℕ) : Finset (ℤ × ℤ) :=
  Ico 1 (m : ℤ) ×ˢ Ico 1 (m : ℤ) ∪ Ico (m : ℤ) (m + n - 1) ×ˢ Ico 1 (n : ℤ)

lemma squares_card (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    #(squares m n) = (m - 1) ^ 2 + (n - 1) ^ 2 := by
  unfold squares
  rw [card_union_of_disjoint, card_product, card_product]
  · simp only [Int.card_Ico]
    rw [show ((m : ℤ) - 1).toNat = m - 1 by omega, show ((n : ℤ) - 1).toNat = n - 1 by omega,
      show ((m : ℤ) + n - 1 - m).toNat = n - 1 by omega, sq, sq]
  · rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_Ico] at h1 h2
    omega

/-- An allowed grid that is 0 on the two squares is 0 everywhere. -/
lemma determined (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hc : Nat.Coprime m n) (h : Grid)
    (hA : Allowed m n h) (h0 : ∀ c ∈ squares m n, h c.1 c.2 = 0) : ∀ x y, h x y = 0 := by
  have s1 : ∀ x y : ℤ, 1 ≤ x → x < m → 1 ≤ y → y < m → h x y = 0 := fun x y a b c d =>
    h0 (x, y) (by simp only [squares, mem_union, mem_product, mem_Ico]; omega)
  have s2 : ∀ x y : ℤ, m ≤ x → x < m + n - 1 → 1 ≤ y → y < n → h x y = 0 := fun x y a b c d =>
    h0 (x, y) (by simp only [squares, mem_union, mem_product, mem_Ico]; omega)
  by_cases hn1 : n = 1
  · have hm1 : m = 1 := by omega
    subst hn1; subst hm1
    intro x y
    simpa using hA.1 x y
  have fill : ∀ Y d : ℕ, ∀ x y : ℤ, y ≤ Y → (m : ℤ) - x ≤ d → 1 ≤ x → x < m → 1 ≤ y → y < n →
      h x y = 0 := by
    intro Y
    induction Y with
    | zero => intro d x y a b c d e f; push_cast at a; omega
    | succ Y ihY =>
      intro d
      induction d with
      | zero => intro x y a b c d e f; push_cast at b; omega
      | succ d ihd =>
        intro x y a b c d' e f
        push_cast at a b
        by_cases hy : y < m
        · exact s1 x y c d' e hy
        · refine last_cell h n m x (y - m + 1) x y (hA.2 _ _) (by omega) (by omega) ?_
          intro u v u1 u2 v1 v2 hne
          by_cases hu : (m : ℤ) ≤ u
          · exact s2 u v hu (by omega) (by omega) (by omega)
          · by_cases hv : v < y
            · exact ihY m u v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            · have : v = y := by omega
              have : u ≠ x := fun hh => hne ⟨hh, this⟩
              exact ihd u v (by push_cast; omega) (by omega) (by omega) (by omega) (by omega)
                (by omega)
  have col := strip m n hm hmn hc h hA 1 (by
    intro x y a b c d
    by_cases hx : x < m
    · exact fill n m x y (by omega) (by omega) a hx c d
    · exact s2 x y (by omega) (by omega) c d)
  intro x y
  have hT : Allowed m n (fun x y => h y x) := by
    constructor <;> intro x y <;> rw [sum_comm]
    · exact hA.2 y x
    · exact hA.1 y x
  exact strip m n hm hmn hc (fun x y => h y x) hT y (by
    intro u v a b c d
    exact col v u c (by omega)) y x le_rfl (by omega)

/-- Asking a fixed list of cells. -/
lemma answers_list (cell : ℕ → ℤ × ℤ) (g : Grid) (q : ℕ) :
    answers (fun l => cell l.length) g q = (List.range q).map fun t => g (cell t).1 (cell t).2 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [answers, ih, List.range_succ, List.map_append]; simp

lemma enough (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hc : Nat.Coprime m n) :
    CanWin m n ((m - 1) ^ 2 + (n - 1) ^ 2) := by
  let cell : ℕ → ℤ × ℤ := fun t => (squares m n).toList.getD t (0, 0)
  refine ⟨fun l => cell l.length, fun g hg => ⟨_, le_rfl, fun g' hg' he => ?_⟩⟩
  rw [answers_list, answers_list] at he
  have hz := determined m n hm hmn hc _ (allowed_sub hg' hg) (by
    intro c hcs
    rw [← mem_toList, List.mem_iff_getElem] at hcs
    obtain ⟨t, ht, rfl⟩ := hcs
    have ht' : t < (m - 1) ^ 2 + (n - 1) ^ 2 := by
      rwa [length_toList, squares_card m n hm (by omega)] at ht
    have := (List.map_inj_left.mp he) t (List.mem_range.mpr ht')
    have e : cell t = (squares m n).toList[t] := List.getD_eq_getElem _ _ ht
    rw [e] at this
    beta_reduce
    linarith)
  funext x y
  have := hz x y
  beta_reduce at this
  linarith

lemma canWin_symm {m n q : ℕ} (h : CanWin m n q) : CanWin n m q := by
  obtain ⟨ask, h⟩ := h
  refine ⟨ask, fun g hg => ?_⟩
  obtain ⟨t, ht, hk⟩ := h g (allowed_symm hg)
  exact ⟨t, ht, fun g' hg' => hk g' (allowed_symm hg')⟩

/-- USA TST 2023 Problem 5. The secret is a grid in which all m × n and n × m rectangles have sum 0
(`Allowed`). Freyja asks cells one by one, and each question may depend on the answers so far
(`ask`). She has won after t questions if no other allowed grid gives the same answers (`Known`).
If m and n are coprime, the smallest number of questions with which she can always win is
(m-1)² + (n-1)². If m and n have a common factor greater than 1, no finite number is enough: for
every way of asking there is one grid (the zero grid) against which she never wins. -/
theorem tst2023_p5 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (Nat.Coprime m n → IsLeast {q | CanWin m n q} ((m - 1) ^ 2 + (n - 1) ^ 2)) ∧
    (¬ Nat.Coprime m n → ∀ ask : List ℝ → ℤ × ℤ, ∃ g : Grid, Allowed m n g ∧
      ∀ t, ¬ Known m n ask g t) := by
  constructor
  · intro hc
    constructor
    · rcases le_total m n with h | h
      · exact enough m n hm h hc
      · have := canWin_symm (enough n m hn h hc.symm)
        rwa [add_comm] at this
    · rintro q ⟨ask, h⟩
      by_contra hlt
      obtain ⟨t, ht, hk⟩ := h _ (allowed_zero m n)
      obtain ⟨g, g1, g2, g3⟩ := second_grid m n t hm hn hc (by omega)
        fun s => ask (answers ask (fun _ _ => 0) s)
      exact g2 (hk g g1 (answers_zero ask g t g3))
  · intro hc ask
    refine ⟨fun _ _ => 0, allowed_zero m n, fun t hk => ?_⟩
    have hd : 0 < m.gcd n := Nat.gcd_pos_of_pos_left _ hm
    have hd2 : m.gcd n ≠ 1 := hc
    obtain ⟨Y, hY⟩ := Infinite.exists_notMem_finset
      ((range t).image fun s => (ask (answers ask (fun _ _ => 0) s)).2)
    have := hk _ (allowed_row m n _ hd (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n) Y)
      (answers_zero ask _ t fun s hs => by
        rw [ite_eq_right]
        intro e
        exact hY (mem_image.mpr ⟨s, mem_range.mpr hs, e⟩))
    have h1 := congrFun (congrFun this 1) Y
    simp only [ite_true, pat] at h1
    rw [ite_eq_right] at h1
    · norm_num at h1
    · rw [Int.zero_emod, Int.emod_eq_of_lt (by norm_num) (by omega)]; norm_num

#print axioms tst2023_p5
