module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.PrimesCongruentOne
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.SumPrimeReciprocals

public import Erdos279.Definitions
public import Mathlib.Tactic

@[expose] public section

/-!
# Mathlib bridge for the analytic formalization

This module pins the mathlib foundations needed by the analytic part of the
paper and relates the project's small foundational primality predicate to
`Nat.Prime`.
-/

namespace Erdos279

theorem isPrime_iff_natPrime (p : Nat) :
    IsPrime p ↔ Nat.Prime p := by
  simp only [IsPrime, Nat.prime_def]

theorem Prime.natPrime (p : Prime) : Nat.Prime p.1 :=
  (isPrime_iff_natPrime p.1).mp p.2

end Erdos279
