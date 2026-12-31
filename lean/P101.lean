import Mathlib

/-- USA TST 2021 Problem 1. Among the integers `s ≥ 4`, there are positive integers `a, b, c, d`
with `s = a + b + c + d` and `s ∣ abc + abd + acd + bcd` exactly when `s` is composite
(that is, not a prime). -/
theorem tst2021_p1 (s : ℕ) (hs : 4 ≤ s) :
    (∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ s = a + b + c + d ∧
      s ∣ a * b * c + a * b * d + a * c * d + b * c * d) ↔ ¬ s.Prime := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, hsum, hdvd⟩ hp
    -- the polynomial `(x - a)(x - b)(x - c)(x - d)` is even modulo `s`, so `-a` is also a root
    have h1 : s ∣ (a + b) * (a + c) * (a + d) := by
      have : (a + b) * (a + c) * (a + d)
          = s * a ^ 2 + (a * b * c + a * b * d + a * c * d + b * c * d) := by
        rw [hsum]; ring
      rw [this]
      exact dvd_add (dvd_mul_right _ _) hdvd
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
      · have := Nat.le_of_dvd (by omega) h3; omega
      · have := Nat.le_of_dvd (by omega) h3; omega
    · have := Nat.le_of_dvd (by omega) h2; omega
  · intro hp
    obtain ⟨u, hu, h2, h3⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    obtain ⟨v, rfl⟩ := hu
    have hv : 2 ≤ v := by
      rcases v with _ | _ | v
      · omega
      · omega
      · omega
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hv
    refine ⟨1, z + 1, x + 1, (x + 1) * (z + 1), by omega, by omega, by omega, by positivity,
      by ring, ⟨(x + 1) * (z + 1), by ring⟩⟩

#print axioms tst2021_p1
