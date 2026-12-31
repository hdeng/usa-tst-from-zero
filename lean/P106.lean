import Mathlib

open Finset

/-- A sum over blocks. -/
lemma sum_blocks (F : ℕ → ℕ) (b a : ℕ) :
    ∑ n ∈ range (a * b), F n = ∑ q ∈ range a, ∑ r ∈ range b, F (q * b + r) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- The counting of step 2, for one `i`. -/
lemma count_one (F : ℕ → ℕ) (N L i : ℕ) (hi : i < 20) (hN : N + i ≤ L * 20) :
    ∑ n ∈ range N, F ((n + i) / 20) + i * F 0 ≤ 20 * ∑ m ∈ range L, F m := by
  have h1 : ∑ k ∈ range (L * 20), F (k / 20) = 20 * ∑ m ∈ range L, F m := by
    rw [sum_blocks, mul_sum]
    apply sum_congr rfl
    intro q _
    rw [sum_congr rfl (g := fun _ => F q)]
    · simp
    · intro r hr
      have := mem_range.1 hr
      congr 1; omega
  have h2 : ∑ k ∈ range (i + N), F (k / 20) = i * F 0 + ∑ n ∈ range N, F ((n + i) / 20) := by
    rw [sum_range_add]
    congr 1
    · rw [sum_congr rfl (g := fun _ => F 0)]
      · simp
      · intro r hr
        have := mem_range.1 hr
        congr 1; omega
    · apply sum_congr rfl; intro n _; rw [add_comm i n]
  rw [← h1, add_comm, ← h2]
  exact sum_le_sum_of_subset (range_subset_range.2 (by omega))

/-- The counting of step 2. -/
lemma count_all (F : ℕ → ℕ) (N L : ℕ) (hN : N + 19 ≤ L * 20) :
    ∑ n ∈ range N, ∑ i ∈ range 20, F ((n + i) / 20) + 190 * F 0 ≤ 400 * ∑ m ∈ range L, F m := by
  rw [sum_comm]
  have h1 : ∑ i ∈ range 20, (∑ n ∈ range N, F ((n + i) / 20) + i * F 0)
      ≤ ∑ i ∈ range 20, 20 * ∑ m ∈ range L, F m :=
    sum_le_sum fun i hi => count_one F N L i (mem_range.1 hi) (by have := mem_range.1 hi; omega)
  rw [sum_add_distrib, ← sum_mul, sum_const, card_range, smul_eq_mul] at h1
  have h2 : ∑ i ∈ range 20, i = 190 := by decide
  rw [h2] at h1
  linarith

lemma sum_shift (F : ℕ → ℕ) (n k : ℕ) :
    ∑ i ∈ range k, F (n + 1 + i) + F n = ∑ i ∈ range k, F (n + i) + F (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, show n + 1 + k = n + (k + 1) by ring]
    omega

/-- The numbers `⌊(n + i)/20⌋`, `i = 0, ..., 19`, add up to `n`. -/
lemma sum_floor (n : ℕ) : ∑ i ∈ range 20, (n + i) / 20 = n := by
  induction n with
  | zero =>
    apply sum_eq_zero
    intro i hi
    have := mem_range.1 hi
    omega
  | succ n ih =>
    have h1 := sum_shift (fun m => m / 20) n 20
    rw [ih] at h1
    omega

/-- `q` values `a`, one value `b`, the other values `c`. -/
lemma sum_three (F : ℕ → ℕ) (a b c q m : ℕ) :
    ∑ i ∈ range (q + 1 + m), F (if i < q then a else if i = q then b else c) = q * F a + F b + m * F c := by
  rw [sum_range_add, sum_range_succ]
  congr 1
  · congr 1
    · rw [sum_congr rfl (g := fun _ => F a)]
      · simp
      · intro i hi; simp only [if_pos (mem_range.1 hi)]
    · simp
  · rw [sum_congr rfl (g := fun _ => F c)]
    · simp
    · intro i _
      rw [if_neg (by omega), if_neg (by omega)]

/-- A number between `∑ l i` and `∑ u i` is a sum of numbers `x i` with `l i ≤ x i ≤ u i`. -/
lemma split (l u : ℕ → ℕ) (hlu : ∀ i, l i ≤ u i) (k n : ℕ) (h1 : ∑ i ∈ range k, l i ≤ n)
    (h2 : n ≤ ∑ i ∈ range k, u i) :
    ∃ x : ℕ → ℕ, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ ∑ i ∈ range k, x i = n := by
  induction k generalizing n with
  | zero => exact ⟨l, fun i => ⟨le_rfl, hlu i⟩, by simp at h2 ⊢; omega⟩
  | succ k ih =>
    rw [sum_range_succ] at h1 h2
    have h3 : ∑ i ∈ range k, l i ≤ ∑ i ∈ range k, u i := sum_le_sum fun i _ => hlu i
    have h4 := hlu k
    obtain ⟨y, hy1, hy2, hy3, hy4⟩ : ∃ y, l k ≤ y ∧ y ≤ u k ∧ ∑ i ∈ range k, l i + y ≤ n ∧
        n ≤ ∑ i ∈ range k, u i + y := by
      rcases le_total (n - ∑ i ∈ range k, l i) (u k) with h | h
      · exact ⟨n - ∑ i ∈ range k, l i, by omega, h, by omega, by omega⟩
      · exact ⟨u k, h4, le_rfl, by omega, h2⟩
    obtain ⟨x, hx, hxs⟩ := ih (n - y) (by omega) (by omega)
    refine ⟨fun i => if i = k then y else x i, ?_, ?_⟩
    · intro i
      by_cases h : i = k
      · subst h; simpa using ⟨hy1, hy2⟩
      · simpa [h] using hx i
    · rw [sum_range_succ, sum_congr rfl (g := fun i => x i)]
      · simp only [if_true]; omega
      · intro i hi
        have := mem_range.1 hi
        simp only [if_neg this.ne]

section
variable (A : ℕ) (f g : ℕ → ℕ) (hf : ∀ i j, i ≤ j → j ≤ A → f j ≤ f i)
  (hT : ∑ i ∈ range (A + 1), f i ≤ A)
  (hg : ∀ x : ℕ → ℕ, g (∑ i ∈ range 20, x i) ≤ ∑ i ∈ range 20, f (x i))

include hg in
/-- Step 2. -/
lemma first : ∑ n ∈ range (20 * A + 1), g n + 190 * f 0 ≤ 400 * ∑ i ∈ range (A + 1), f i := by
  refine le_trans ?_ (count_all f (20 * A + 1) (A + 1) (by omega))
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro n _
  have := hg fun i => (n + i) / 20
  rwa [sum_floor] at this

/-- The length of row `j`. -/
def row (j : ℕ) : ℕ := ((range (A + 1)).filter fun n => j < f n).card

include hf in
lemma row_spec (j n : ℕ) (hn : n ≤ A) (h : row A f j ≤ n) : f n ≤ j := by
  by_contra hlt
  push Not at hlt
  have h1 : range (n + 1) ⊆ (range (A + 1)).filter fun n => j < f n := by
    intro m hm
    have := mem_range.1 hm
    exact mem_filter.2 ⟨mem_range.2 (by omega), hlt.trans_le (hf m n (by omega) hn)⟩
  have h2 := card_le_card h1
  rw [card_range] at h2
  rw [row] at h; omega

include hf in
lemma row_anti (j : ℕ) : row A f j ≤ row A f 0 := by
  apply card_le_card
  intro n hn
  rw [mem_filter] at hn ⊢
  exact ⟨hn.1, by omega⟩

/-- Counting cells by rows. -/
lemma layer (F : ℕ → ℕ) (K J : ℕ) (hJ : ∀ n < K, F n ≤ J) :
    ∑ n ∈ range K, F n = ∑ j ∈ range J, ((range K).filter fun n => j < F n).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [← card_filter]
  have : (range J).filter (fun j => j < F n) = range (F n) := by
    ext j
    have := hJ n (mem_range.1 hn)
    simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

include hf hT in
lemma f_end : row A f 0 ≤ A := by
  by_contra h
  push Not at h
  have h1 : (range (A + 1)).card ≤ ((range (A + 1)).filter fun n => 0 < f n).card := by
    rw [card_range]; exact h
  have h2 := eq_of_subset_of_card_le (filter_subset _ _) h1
  have h3 : ∑ i ∈ range (A + 1), 1 ≤ ∑ i ∈ range (A + 1), f i := by
    apply sum_le_sum
    intro i hi
    rw [← h2] at hi
    exact (mem_filter.1 hi).2
  simp only [sum_const, card_range, smul_eq_mul] at h3
  omega

include hf hT hg in
/-- Step 3. -/
lemma second : ∑ n ∈ range (20 * A + 1), g n + 190 * row A f 0 ≤ 400 * ∑ i ∈ range (A + 1), f i := by
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ n ∈ range (20 * A + 1), g n := ⟨_, rfl⟩
  have h1 := count_all (row A f) N (N + f 0 + 1) (by omega)
  have h2 : ∑ i ∈ range (A + 1), f i = ∑ m ∈ range (N + f 0 + 1), row A f m :=
    layer f (A + 1) _ fun n hn => by have := hf 0 n (Nat.zero_le _) (by omega); omega
  rw [h2]
  refine le_trans ?_ h1
  apply Nat.add_le_add_right
  rw [layer g (20 * A + 1) N fun n hn => by
    rw [hN]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 hn)]
  apply sum_le_sum
  intro j _
  have h3 : (range (20 * A + 1)).filter (fun n => j < g n) ⊆ range (∑ i ∈ range 20, row A f ((j + i) / 20)) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    rw [mem_range]
    by_contra hle
    push Not at hle
    obtain ⟨x, hx, hxs⟩ := split (fun i => row A f ((j + i) / 20)) (fun _ => A)
      (fun i => (row_anti A f hf _).trans (f_end A f hf hT)) 20 n hle (by simp; omega)
    have h4 := hg x
    have h5 : ∑ i ∈ range 20, f (x i) ≤ ∑ i ∈ range 20, (j + i) / 20 :=
      sum_le_sum fun i _ => row_spec A f hf _ _ (hx i).2 (hx i).1
    rw [sum_floor] at h5
    rw [hxs] at h4
    omega
  have h4 := card_le_card h3
  rwa [card_range] at h4

include hf hT hg in
/-- Step 4. -/
lemma third : ∑ n ∈ range (20 * A + 1), g n ≤ 190 * (row A f 0 * f 0) + 20 * ∑ i ∈ range (A + 1), f i := by
  obtain ⟨w, hw⟩ : ∃ w, w = row A f 0 := ⟨_, rfl⟩
  have hwA : w ≤ A := hw ▸ f_end A f hf hT
  have hw0 : ∀ n, w ≤ n → n ≤ A → f n = 0 := fun n h1 h2 =>
    Nat.le_zero.1 (row_spec A f hf 0 n h2 (hw ▸ h1))
  rw [← hw]
  -- the numbers from `20 w` on
  have h1 : ∑ n ∈ range (20 * A + 1), g n = ∑ n ∈ range (20 * w), g n := by
    symm
    apply sum_subset (range_subset_range.2 (by omega))
    intro n hn hn'
    rw [mem_range] at hn hn'
    obtain ⟨x, hx, hxs⟩ := split (fun _ => w) (fun _ => A) (fun _ => hwA) 20 n (by simp; omega) (by simp; omega)
    have h4 := hg x
    rw [hxs, sum_eq_zero fun i _ => hw0 _ (hx i).1 (hx i).2] at h4
    omega
  rw [h1, sum_blocks]
  have h2 : ∀ q ∈ range 20, ∑ r ∈ range w, g (q * w + r) ≤ (19 - q) * (w * f 0) + ∑ i ∈ range (A + 1), f i := by
    intro q hq
    have hq := mem_range.1 hq
    have h3 : ∀ r ∈ range w, g (q * w + r) ≤ (19 - q) * f 0 + f r := by
      intro r _
      have h4 := hg fun i => if i < q then w else if i = q then r else 0
      have h5 : ∑ i ∈ range 20, (if i < q then w else if i = q then r else 0) = q * w + r := by
        have h7 := sum_three (fun x => x) w r 0 q (19 - q)
        rw [show q + 1 + (19 - q) = 20 by omega] at h7
        simpa using h7
      have h6 : ∑ i ∈ range 20, f (if i < q then w else if i = q then r else 0) = (19 - q) * f 0 + f r := by
        have h7 := sum_three f w r 0 q (19 - q)
        rw [show q + 1 + (19 - q) = 20 by omega, hw0 w le_rfl hwA] at h7
        rw [h7]; ring
      rwa [h5, h6] at h4
    refine (sum_le_sum h3).trans ?_
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
    apply Nat.add_le_add
    · apply le_of_eq; ring
    · exact sum_le_sum_of_subset (range_subset_range.2 (by omega))
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_const, card_range, smul_eq_mul]
  have : ∑ q ∈ range 20, (19 - q) = 190 := by decide
  rw [this]

include hf hT hg in
/-- Step 5. -/
lemma upper (hA : A = 300) (K : ℕ) (hK : K = 20 * A + 1) : ∑ n ∈ range K, g n ≤ 115440 := by
  subst hK
  have h1 := first A f g hg
  have h2 := second A f g hf hT hg
  have h3 := third A f g hf hT hg
  rcases Nat.lt_or_ge (f 0) 24 with h | h
  · rcases Nat.lt_or_ge (row A f 0) 24 with h' | h'
    · have : row A f 0 * f 0 ≤ 23 * 23 := Nat.mul_le_mul (by omega) (by omega)
      omega
    · omega
  · omega
end

lemma stairs (k d : ℕ) : 2 * ∑ n ∈ range (k + d), (k - n) = k * (k + 1) := by
  rw [sum_range_add]
  have h1 : ∑ x ∈ range d, (k - (k + x)) = 0 := sum_eq_zero fun x _ => by omega
  rw [h1, add_zero]
  clear h1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    linarith

/-- USA TST 2023 Problem 3. Over all pairs of functions `f, g` from the nonnegative integers to
themselves with (i) `f(0) ≥ f(1) ≥ ... ≥ f(300) ≥ 0`, (ii) `f(0) + ... + f(300) ≤ 300` and
(iii) `g(n_1 + ... + n_20) ≤ f(n_1) + ... + f(n_20)` for all nonnegative integers `n_1, ..., n_20`,
the greatest possible value of `g(0) + g(1) + ... + g(6000)` is `115440`. -/
theorem tst2023_p3 :
    IsGreatest {S : ℕ | ∃ f g : ℕ → ℕ, (∀ i < 300, f (i + 1) ≤ f i) ∧
      ∑ i ∈ range 301, f i ≤ 300 ∧
      (∀ x : Fin 20 → ℕ, g (∑ i, x i) ≤ ∑ i, f (x i)) ∧
      S = ∑ n ∈ range 6001, g n} 115440 := by
  constructor
  · refine ⟨fun n => 24 - n, fun n => 480 - n, fun i _ => by simp only; omega, ?_, ?_, ?_⟩
    · have h := stairs 24 277
      rw [show 24 + 277 = 301 from rfl] at h
      show ∑ i ∈ range 301, (24 - i) ≤ 300
      omega
    · intro x
      have h1 : ∑ i : Fin 20, 24 ≤ ∑ i : Fin 20, ((24 - x i) + x i) := sum_le_sum fun i _ => by omega
      rw [sum_add_distrib] at h1
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
      simp only
      omega
    · have h := stairs 480 5521
      rw [show 480 + 5521 = 6001 from rfl] at h
      show 115440 = ∑ n ∈ range 6001, (480 - n)
      omega
  · rintro S ⟨f, g, hf, hT, hg, hS⟩
    rw [hS]
    refine upper 300 f g ?_ (by norm_num; exact hT) ?_ rfl 6001 (by norm_num)
    · intro i j hij
      induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j _ ih => intro hj; exact (hf j (by omega)).trans (ih (by omega))
    · intro x
      have := hg fun i => x i
      rwa [Fin.sum_univ_eq_sum_range (fun i => x i), Fin.sum_univ_eq_sum_range (fun i => f (x i))] at this

#print axioms tst2023_p3
