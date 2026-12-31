import Mathlib

/-- One round: cards (red, blue) and the number k give the cards (k · red + blue, red). -/
def cardRound (c : ℤ × ℤ) (k : ℕ) : ℤ × ℤ := (k * c.1 + c.2, c.1)

/-- Mr. Fat goes through the whole sequence, first number first. -/
def play (ks : List ℕ) (c : ℤ × ℤ) : ℤ × ℤ := ks.foldl cardRound c

/-- What Ms. Taf has seen after N submissions. `next` says which cards she hands in, given all the
cards she got back before. -/
def transcript (next : List (ℤ × ℤ) → ℤ × ℤ) (ks : List ℕ) : ℕ → List (ℤ × ℤ)
  | 0 => []
  | N + 1 => transcript next ks N ++ [play ks (next (transcript next ks N))]

/-- N submissions are enough if she has a way to choose the cards (`next`) and a way to read off
the sequence (`guess`) that works for every sequence in K. -/
def Enough (K : Set (List ℕ)) (N : ℕ) : Prop :=
  ∃ (next : List (ℤ × ℤ) → ℤ × ℤ) (guess : List (ℤ × ℤ) → List ℕ), ∀ ks ∈ K, guess (transcript next ks N) = ks

lemma play_inv (ks : List ℕ) (h : ∀ k ∈ ks, 0 < k) :
    0 < (play ks (2, 1)).2 ∧ (play ks (2, 1)).2 < (play ks (2, 1)).1 ∧
      (2 ≤ (play ks (2, 1)).1) ∧ (ks ≠ [] → 2 < (play ks (2, 1)).1) := by
  induction ks using List.reverseRecOn with
  | nil => simp [play]
  | append_singleton l k ih =>
    obtain ⟨h1, h2, h3, -⟩ := ih fun e he => h e (by simp [he])
    have hk : (1 : ℤ) ≤ k := by exact_mod_cast h k (by simp)
    have e : play (l ++ [k]) (2, 1) = cardRound (play l (2, 1)) k := by simp [play]
    rw [e]
    generalize play l (2, 1) = c at *
    obtain ⟨r, b⟩ := c
    simp only [cardRound] at *
    have : r ≤ k * r := by nlinarith
    refine ⟨by omega, by omega, by omega, fun _ => by omega⟩

/-- Undoing the rounds one by one: the start (2, 1) separates all sequences of all lengths. -/
lemma play_inj (ks : List ℕ) : ∀ ks' : List ℕ, (∀ k ∈ ks, 0 < k) → (∀ k ∈ ks', 0 < k) →
    play ks (2, 1) = play ks' (2, 1) → ks = ks' := by
  induction ks using List.reverseRecOn with
  | nil =>
    intro ks' _ h2 h
    by_contra hne
    have := (play_inv ks' h2).2.2.2 (fun h => hne h.symm)
    rw [← h] at this
    simp [play] at this
  | append_singleton l k ih =>
    intro ks' h1 h2 h
    rcases List.eq_nil_or_concat ks' with rfl | ⟨l', k', rfl⟩
    · have := (play_inv _ h1).2.2.2 (by simp)
      rw [h] at this
      simp [play] at this
    · rw [List.concat_eq_append] at h h2 ⊢
      have a1 : ∀ e ∈ l, 0 < e := fun e he => h1 e (by simp [he])
      have a2 : ∀ e ∈ l', 0 < e := fun e he => h2 e (by simp [he])
      have b1 := play_inv l a1
      have b2 := play_inv l' a2
      have e1 : play (l ++ [k]) (2, 1) = cardRound (play l (2, 1)) k := by simp [play]
      have e2 : play (l' ++ [k']) (2, 1) = cardRound (play l' (2, 1)) k' := by simp [play]
      rw [e1, e2] at h
      have key : play l (2, 1) = play l' (2, 1) ∧ k = k' := by
        generalize play l (2, 1) = c at *
        generalize play l' (2, 1) = c' at *
        obtain ⟨r, b⟩ := c
        obtain ⟨r', b'⟩ := c'
        simp only [cardRound, Prod.mk.injEq] at *
        obtain ⟨h3, rfl⟩ := h
        have hk : (k : ℤ) = k' := by
          rcases lt_trichotomy (k : ℤ) k' with h | h | h
          · nlinarith
          · exact h
          · nlinarith
        rw [hk] at h3
        exact ⟨⟨rfl, by omega⟩, by exact_mod_cast hk⟩
      rw [ih l' a1 a2 key.1, key.2]

/-- USA TST 2008 Problem 8. The answer is once. `Enough K N` says that N submissions, each allowed
to depend on the earlier results, are enough to find every sequence in K. The least such N is 1,
both when Ms. Taf knows the length n (first part, for every n ≥ 1) and when she does not know it
(second part, all nonempty sequences of positive integers together). -/
theorem tst2008_p8 :
    (∀ n : ℕ, 0 < n → IsLeast {N | Enough {ks | ks.length = n ∧ ∀ k ∈ ks, 0 < k} N} 1) ∧
    IsLeast {N | Enough {ks | ks ≠ [] ∧ ∀ k ∈ ks, 0 < k} N} 1 := by
  classical
  have one : ∀ K : Set (List ℕ), (∀ ks ∈ K, ∀ k ∈ ks, 0 < k) → Enough K 1 := by
    intro K hK
    refine ⟨fun _ => (2, 1), fun t => if h : ∃ ks ∈ K, [play ks (2, 1)] = t then h.choose else [],
      fun ks hks => ?_⟩
    have hex : ∃ ls ∈ K, [play ls (2, 1)] = transcript (fun _ => (2, 1)) ks 1 :=
      ⟨ks, hks, by simp [transcript]⟩
    refine (dite_eq_left hex).trans ?_
    obtain ⟨h1, h2⟩ := hex.choose_spec
    apply play_inj _ _ (hK _ h1) (hK _ hks)
    simpa [transcript] using h2
  have zero : ∀ K : Set (List ℕ), ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ N, Enough K N → 1 ≤ N := by
    intro K a ha b hb hab N hN
    by_contra h
    obtain rfl : N = 0 := by omega
    obtain ⟨next, guess, hg⟩ := hN
    exact hab ((hg a ha).symm.trans (hg b hb))
  constructor
  · intro n hn
    refine ⟨one _ fun ks h => h.2, fun N hN => ?_⟩
    refine zero {ks | ks.length = n ∧ ∀ k ∈ ks, 0 < k} (List.replicate n 1) ⟨by simp, by simp⟩ (List.replicate n 2) ⟨by simp, by simp⟩
      ?_ N hN
    intro h
    have := congrArg List.sum h
    simp at this
    omega
  · refine ⟨one _ fun ks h => h.2, fun N hN => ?_⟩
    exact zero {ks | ks ≠ [] ∧ ∀ k ∈ ks, 0 < k} [1] ⟨by simp, by simp⟩ [2] ⟨by simp, by simp⟩ (by simp) N hN

#print axioms tst2008_p8
