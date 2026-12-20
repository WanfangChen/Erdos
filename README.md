# Lean 4 formalization of Erdős Problem 279

This project contains an unconditional Lean 4 proof of the affirmative
statement of Erdős Problem 279.

The exact formal statement is:

```lean
def GlobalAffirmative : Prop :=
  ∀ k : Nat, 3 ≤ k → P k
```

where `P k` says that there is one choice of a canonical residue class
modulo every prime which covers every sufficiently large integer with
quotient at least `k`.

The final theorem is:

```lean
theorem Erdos279.globalAffirmative :
    Erdos279.GlobalAffirmative
```

It has no mathematical hypotheses.

The exact affirmative right-hand side of DeepMind's
`FormalConjectures/ErdosProblems/279.lean` is reproduced as
`Erdos279.DeepMindErdos279Affirmative`.  The bridge theorem

```lean
theorem Erdos279.globalAffirmative_iff_deepMindErdos279Affirmative :
    Erdos279.GlobalAffirmative ↔ Erdos279.DeepMindErdos279Affirmative
```

proves that the two encodings are logically equivalent, and
`Erdos279.deepMindErdos279Affirmative` proves the DeepMind proposition
unconditionally.

## Palomar comparison

This branch ports the [original Lean development](https://github.com/WanfangChen/Erdos/tree/585b714d5146fc12926dbff54bc0afd765452481)
to Lean 4.37.1. The theorem in `Challenge.lean` uses only Mathlib's natural
prime predicate and elementary arithmetic. The independent `Solution.lean`
proves the identical declaration from `Erdos279.deepMindErdos279Affirmative`.
The deliberate hole in the challenge is isolated from the solution.

For a fixed k, choose one residue per prime before choosing the integer n.
The threshold is common to the whole assignment. The construction keeps a
large prime in reserve to cover one class and uses a multiplicative semigroup
to organize the remaining targets. At each stage the sieve bounds the number
of targets that still need a prime. Estimates in fixed arithmetic progressions
supply sufficiently many fresh primes. The updates preserve earlier coverage,
and each prime's assignment stabilizes. The limiting assignment covers a tail.

The paper credits OpenAI's GPT-5.6-sol with generating the mathematical proof.
See `formalization.yaml` for the scope, provenance, and review history.

## Verification

- Lean toolchain: `v4.37.1`
- libraries: Mathlib and its pinned dependencies
- permitted dependencies for the solution:
  `propext`, `Classical.choice`, and `Quot.sound`

Those three are standard Lean logical principles, not assumptions introduced
by this project.

Run the build and axiom audit on Windows:

```powershell
./verify.ps1
```

Run the individual checks on Linux with Comparator's system dependencies installed.

```text
lake build
lake env lean Erdos279/Audit.lean
lake comparator --config comparator.json
```

The repository deliberately excludes `.lake/`. Lake reconstructs that
dependency and build cache from the committed `lakefile.toml`,
`lake-manifest.json`, and `lean-toolchain`.

GitHub Actions runs the build, replay-checks the compiled environment with
`leanchecker`, rejects unfinished proof placeholders, and verifies the
trusted dependencies of the final theorem on every push and pull request.

## Proof architecture

The formalization includes:

- the exact quantifier structure and equivalence of the integer, natural,
  and congruence formulations;
- finite-CSP compactness and the transfer from staged assignments to one
  global residue assignment;
- the controller semigroup, hub class, causal updates, stabilization, and
  completion of all target classes;
- fixed arithmetic-progression PNT, derived in Lean from Mathlib's
  Wiener–Ikehara theorem and Dirichlet L-series results;
- reciprocal divergence and density meshes for controller primes;
- an imported-and-audited Mathlib Selberg upper sieve;
- a translated-interval Selberg bound with explicit remainder control;
- a two-residue quotient sieve for each hard layer;
- uniform error estimates at the cutoff `⌊X^(1/64)⌋`;
- summation over all hard layers, the controller-reservoir capacity gap,
  and the final dynamic construction.

The last analytic step uses a direct two-residue Selberg sieve.  It proves
the bound needed by the paper's construction without requiring a separate
formalization of Bombieri–Vinogradov or Selberg–Delange.

## Main files

- `Erdos279/Definitions.lean`: exact statement.
- `Erdos279/ArithmeticProgressionPrimeCountingPNT.lean`: fixed AP PNT.
- `Erdos279/ShiftedIntervalSelberg.lean`: translated interval sieve.
- `Erdos279/DualResidueSieve.lean`: two-residue hard-layer covering.
- `Erdos279/DualSieveAsymptotic.lean`: uniform asymptotic bound.
- `Erdos279/DirectUniformHardReduction.lean`: capacity comparison and the
  unconditional final theorem.
- `Erdos279/DeepMindBridge.lean`: exact equivalence with the Formal Conjectures
  statement.
- `Erdos279/Audit.lean`: kernel dependency audit.
