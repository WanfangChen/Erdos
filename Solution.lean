module

public import Erdos279.DeepMindBridge

public section

/-- The exact question follows from the unconditional proof via the original bridge. -/
theorem Erdos279.erdos_279 :
    ∀ k : Nat, k ≥ 3 →
    ∃ a : Nat → Nat, ∃ N : Nat, (∀ p : Nat, p.Prime → a p < p) ∧
    ∀ n ≥ N, ∃ p : Nat, ∃ t ≥ k, p.Prime ∧ n = a p + t * p := by
  exact Erdos279.deepMindErdos279Affirmative
