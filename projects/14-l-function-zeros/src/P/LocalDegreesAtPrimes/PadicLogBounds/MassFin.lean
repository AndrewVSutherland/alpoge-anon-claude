module

public import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.ErrBound
public import P.LocalDegreesAtPrimes.PadicLogBounds.EvalEvalNonneg

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.ModelCondition
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem massFin {C : ℝ} (hC : 16 * 90 + 416 ≤ C) : d.IsCoprimeMassCondition C := by
  intro k E p hp
  obtain ⟨hD, hErrBound⟩ := ResTrivTheory.errBound d E (by norm_num : (0 : ℝ) ≤ 90)
    (logNonnegENNReal d le_rfl) hC hp
  exact ⟨ArithmeticGaussianGeometry.massInProof E.toData E.fin (ResTrivTheory.zModNeZero_3 ℚ hp), hD, hErrBound⟩

end ZeroFreeHalfPlane.ModelCondition
