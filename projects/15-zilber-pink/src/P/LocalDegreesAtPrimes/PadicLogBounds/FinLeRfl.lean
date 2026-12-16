module

public import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop4
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PadicValIntBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Range
public import P.LocalDegreesAtPrimes.PadicLogBounds.EvalEvalNonneg

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.ModelCondition
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem finInProof_7 {C : ℝ} (hC : 90 + 96 ≤ C) : d.PrimesLogCondition_3 C := by
  intro k E h₀
  refine ⟨PadicValIntPureTheory.rangeInProof_2 E, PadicValIntPureTheory.rangeNonneg_2 E,
    fun s => PadicValIntPureTheory.rangeLeLog d E (logNonnegENNReal d le_rfl) hC h₀ s, ?_⟩
  intro u ℓ z' R' hu hoff fin hz
  exact PadicValIntPureTheory.padicValIntBound_2 d E ℓ h₀ hu hoff fin hz

end ZeroFreeHalfPlane.ModelCondition
