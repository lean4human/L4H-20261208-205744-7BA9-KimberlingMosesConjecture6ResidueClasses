import Mathlib.Order.Monotone.Basic

/-- Increasing sequences of positive integers, indexed from zero, that partition
the positive integers and satisfy the complementary equation in Conjecture 6. -/
structure KimberlingMoses6Solution (h k : ℕ) (a b : ℕ → ℕ) : Prop where
  a_mono : StrictMono a
  b_mono : StrictMono b
  a_pos : ∀ n : ℕ, 0 < a n
  b_pos : ∀ n : ℕ, 0 < b n
  disjoint : ∀ i j : ℕ, a i ≠ b j
  covers : ∀ x : ℕ, 0 < x → (∃ i : ℕ, a i = x) ∨ (∃ j : ℕ, b j = x)
  b_zero : b 0 = 1
  equation : ∀ n : ℕ, a n = b (h * n) + b (k * h * n)

/-- The residue-class assertion of Kimberling–Moses Conjecture 6,
J. Integer Sequences 24 (2021), Article 21.3.3, §3, p. 8. -/
def wishpool_target_prop : Prop :=
  ∀ (h k : ℕ) (a b : ℕ → ℕ), 2 ≤ h → 2 ≤ k → KimberlingMoses6Solution h k a b →
    ∀ x : ℕ, 0 < x →
      ((∃ n : ℕ, a n = x) ↔
        ∃ i : ℕ, i ≤ k ∧ x % ((k + 1) * (2 * k + h + 1)) =
          a i % ((k + 1) * (2 * k + h + 1)))
