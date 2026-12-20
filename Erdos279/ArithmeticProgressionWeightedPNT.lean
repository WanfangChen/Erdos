module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LSeries.WienerIkehara

@[expose] public section

/-!
# The von Mangoldt prime number theorem in a fixed arithmetic progression

Apply Mathlib's Wiener–Ikehara theorem to the von Mangoldt function restricted
to a reduced residue class. Its partial sums are bounded by the unrestricted
Chebyshev sum. The residue of the L-series gives the limiting density.
-/

namespace Erdos279

open ArithmeticFunction ArithmeticFunction.vonMangoldt Filter Topology

/-- The weighted prime number theorem for each fixed reduced residue class. -/
theorem weightedProgressionPNT
    {q a : Nat} (hq : 0 < q) (ha : a.Coprime q) :
    Tendsto (fun N : Nat =>
      (∑ n ∈ Finset.range N, residueClass (a : ZMod q) n) / (N : Real))
      atTop (𝓝 ((Nat.totient q : Real)⁻¹)) := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  apply WienerIkehara.tendsto_sum_range_div
    (C := Real.log 4 + 4) (G := LFunctionResidueClassAux (a : ZMod q))
  refine ⟨fun n => residueClass_nonneg _ n, ?_, continuousOn_LFunctionResidueClassAux _, ?_⟩
  · intro N
    exact le_trans (Finset.sum_le_sum fun i _ => residueClass_le (a : ZMod q) i)
      (Chebyshev.sum_range_vonMangoldt_le N)
  · simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
      eqOn_LFunctionResidueClassAux hu

end Erdos279
