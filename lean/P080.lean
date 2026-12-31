import Mathlib

open Finset

/-- One round: the guesses of the n rivals, and then the correct answer. -/
structure Round (n : ℕ) (A : Type*) where
  guess : Fin n → A
  correct : A

/-- A way of playing: from the rounds before (latest first) and the guesses of the rivals in this
round it gives your guess. -/
abbrev Play (n : ℕ) (A : Type*) := List (Round n A) → (Fin n → A) → A

section
variable {n : ℕ} {A : Type*} [DecidableEq A]

/-- Your score, starting from s: a wrong guess costs 1. Rounds are listed latest first. -/
def mine (play : Play n A) (s : ℤ) : List (Round n A) → ℤ
  | [] => s
  | r :: rs => mine play s rs - if play rs r.guess = r.correct then 0 else 1

/-- The score of rival c, starting from s: a wrong guess costs 2. -/
def rival (c : Fin n) (s : ℤ) : List (Round n A) → ℤ
  | [] => s
  | r :: rs => rival c s rs - if r.guess c = r.correct then 0 else 2

/-- A card whose members all give the same answer. -/
def Agree (g : Fin n → A) (S : Finset (Fin n)) : Prop := ∀ x ∈ S, ∀ y ∈ S, g x = g y

open Classical in
/-- The answer copied while holding the cards Q: from a card whose members agree, if there is one,
otherwise from rival z. -/
noncomputable def copy (z : Fin n) (Q : Finset (Finset (Fin n))) (g : Fin n → A) : A :=
  if h : ∃ S ∈ Q, S.Nonempty ∧ Agree g S then g h.choose_spec.2.1.choose else g z

open Classical in
/-- The cards after a round. -/
noncomputable def update (z : Fin n) (Q : Finset (Finset (Fin n))) (r : Round n A) :
    Finset (Finset (Fin n)) :=
  if copy z Q r.guess = r.correct then Q
  else if h : ∃ S ∈ Q, S.Nonempty ∧ Agree r.guess S then Q.erase h.choose
  else if (univ.filter fun c => r.guess c = r.correct).Nonempty then
    insert (univ.filter fun c => r.guess c = r.correct) Q
  else Q

/-- The cards after a list of rounds. -/
noncomputable def cards (z : Fin n) : List (Round n A) → Finset (Finset (Fin n))
  | [] => ∅
  | r :: rs => update z (cards z rs) r

/-- (cards with c) minus (cards without c). -/
def bal (c : Fin n) (Q : Finset (Finset (Fin n))) : ℤ := ∑ S ∈ Q, if c ∈ S then 1 else -1

/-- What holds at all times. -/
lemma invariant (z : Fin n) (s : ℤ) (s' : Fin n → ℤ) : ∀ rs : List (Round n A),
    (∀ S ∈ cards z rs, S.Nonempty ∧ S ≠ univ) ∧
    ∀ c, (rival c (s' c) rs - mine (fun h g => copy z (cards z h) g) s rs) ≤
      s' c - s + bal c (cards z rs) := by
  intro rs
  induction rs with
  | nil => exact ⟨by simp [cards], fun c => by simp [rival, mine, bal, cards]⟩
  | cons r rs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hc1 : cards z (r :: rs) = update z (cards z rs) r := rfl
    have hc2 : mine (fun h g => copy z (cards z h) g) s (r :: rs) =
      mine (fun h g => copy z (cards z h) g) s rs -
        if copy z (cards z rs) r.guess = r.correct then 0 else 1 := rfl
    have hc3 : ∀ c, rival c (s' c) (r :: rs) =
      rival c (s' c) rs - if r.guess c = r.correct then 0 else 2 := fun _ => rfl
    rw [hc1, hc2]
    simp only [hc3]
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = cards z rs := ⟨_, rfl⟩
    rw [← hQ] at ih1 ih2 ⊢
    by_cases h1 : copy z Q r.guess = r.correct
    · have hu : update z Q r = Q := by unfold update; exact ite_eq_left h1
      rw [hu]
      refine ⟨ih1, fun c => ?_⟩
      rw [ite_eq_left h1]
      have := ih2 c
      split_ifs <;> omega
    · unfold update
      simp only [ite_eq_right h1]
      by_cases h2 : ∃ S ∈ Q, S.Nonempty ∧ Agree r.guess S
      · -- a card is thrown away
        rw [dite_eq_left h2]
        have hS := h2.choose_spec
        have hcopy : copy z Q r.guess = r.guess hS.2.1.choose := dite_eq_left h2
        have hwrong : ∀ c ∈ h2.choose, r.guess c ≠ r.correct := by
          intro c hc e
          apply h1
          rw [hcopy, hS.2.2 _ hS.2.1.choose_spec c hc, e]
        refine ⟨fun S hS' => ih1 S (mem_of_mem_erase hS'), fun c => ?_⟩
        have h3 := ih2 c
        have h4 : bal c Q = bal c (Q.erase h2.choose) + if c ∈ h2.choose then 1 else -1 := by
          unfold bal; exact (sum_erase_add _ _ hS.1).symm
        by_cases hc : c ∈ h2.choose
        · rw [ite_eq_left hc] at h4
          rw [ite_eq_right (hwrong c hc)]; omega
        · rw [ite_eq_right hc] at h4
          split_ifs <;> omega
      · rw [dite_eq_right h2]
        have hcopy : copy z Q r.guess = r.guess z := dite_eq_right h2
        by_cases h3 : (univ.filter fun c => r.guess c = r.correct).Nonempty
        · -- a new card is written
          rw [ite_eq_left h3]
          have hnew : (univ.filter fun c => r.guess c = r.correct) ∉ Q := by
            intro h
            refine h2 ⟨_, h, h3, fun x hx y hy => ?_⟩
            exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
          refine ⟨fun S hS => ?_, fun c => ?_⟩
          · rcases mem_insert.mp hS with rfl | hS
            · refine ⟨h3, fun e => h1 ?_⟩
              have : z ∈ univ.filter fun c => r.guess c = r.correct := by rw [e]; exact mem_univ z
              rw [hcopy]; exact (mem_filter.mp this).2
            · exact ih1 S hS
          · have h4 := ih2 c
            unfold bal at h4 ⊢
            rw [sum_insert hnew]
            simp only [mem_filter, mem_univ, true_and]
            split_ifs <;> omega
        · rw [ite_eq_right h3]
          refine ⟨ih1, fun c => ?_⟩
          have h4 := ih2 c
          have : r.guess c ≠ r.correct := fun e => h3 ⟨c, by simp [e]⟩
          rw [ite_eq_right this]; omega

lemma bal_le (c : Fin n) (Q : Finset (Finset (Fin n))) (h : ∀ S ∈ Q, S.Nonempty ∧ S ≠ univ) :
    bal c Q ≤ 2 ^ (n - 1) - 1 := by
  classical
  have h1 : bal c Q ≤ #(Q.filter fun S => c ∈ S) := by
    rw [card_filter]; push_cast
    unfold bal
    exact sum_le_sum fun S _ => by split_ifs <;> simp
  have h2 : insert univ (Q.filter fun S => c ∈ S) ⊆
      ((univ.erase c).powerset).image (insert c) := by
    intro S hS
    have hc : c ∈ S := by
      rcases mem_insert.mp hS with rfl | hS
      · exact mem_univ c
      · exact (mem_filter.mp hS).2
    refine mem_image.mpr ⟨S.erase c, mem_powerset.mpr (erase_subset_erase _ (subset_univ _)),
      insert_erase hc⟩
  have h3 := (card_le_card h2).trans card_image_le
  rw [card_insert_of_notMem (fun h' => (h _ (mem_filter.mp h').1).2 rfl), card_powerset,
    card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin] at h3
  have h4 : ((#(Q.filter fun S => c ∈ S) : ℤ)) + 1 ≤ 2 ^ (n - 1) := by exact_mod_cast h3
  linarith
end

/-- USA TST 2017 Problem 4. There are n > 1 rivals. In each round you see the guesses of all rivals
before you write your own guess, then the correct answer is announced. A wrong guess costs a rival 2
points and costs you 1 point. If at some time your score `me` is at least 2^(n-1) larger than the
score `other c` of every rival c, then you have a way of playing such that after every possible
list of further rounds your score is larger than the score of every rival. So you win, whenever the
contest ends. (Guesses are elements of any set A. The guess may depend on everything seen since that
time.) -/
theorem tst2017_p4 (n : ℕ) (hn : 1 < n) (A : Type*) [DecidableEq A] (me : ℤ) (other : Fin n → ℤ)
    (lead : ∀ c, other c + 2 ^ (n - 1) ≤ me) :
    ∃ play : Play n A, ∀ rounds : List (Round n A), ∀ c : Fin n,
      rival c (other c) rounds < mine play me rounds := by
  let z : Fin n := ⟨0, by omega⟩
  refine ⟨fun h g => copy z (cards z h) g, fun rounds c => ?_⟩
  obtain ⟨h1, h2⟩ := invariant (A := A) z me other rounds
  have h3 := h2 c
  have h4 := bal_le c _ h1
  have h5 := lead c
  linarith

#print axioms tst2017_p4
