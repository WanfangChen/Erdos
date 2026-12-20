module

public import Mathlib.Data.Nat.Prime.Basic

public section

/-!
# Erdős Problem 279

For each fixed natural number $k$ at least three, choose one canonical residue
for each prime. Every integer beyond a common threshold must equal that residue
plus at least $k$ copies of the prime, for some prime that can depend on the integer.
Values of the residue function at non-primes are irrelevant. A natural quotient
is equivalent here to an integer quotient because the lower bound is positive.

The question is recorded at [Erdős Problems](https://www.erdosproblems.com/279).
-/

/-- The affirmative answer to Erdős Problem 279. -/
theorem Erdos279.erdos_279 :
    ∀ k : Nat, k ≥ 3 →
    ∃ a : Nat → Nat, ∃ N : Nat, (∀ p : Nat, p.Prime → a p < p) ∧
    ∀ n ≥ N, ∃ p : Nat, ∃ t ≥ k, p.Prime ∧ n = a p + t * p := by
  sorry
