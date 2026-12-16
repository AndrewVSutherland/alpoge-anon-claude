module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.GeneralTypeAdjoin

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.ModelCondition
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry

theorem logNonneg_60 (a b c : ℕ) : 0 ≤ Real.log ((a : ℝ) * b * c) := by
  have h : ((a : ℝ) * b * c) = ((a * b * c : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

end ZeroFreeHalfPlane.ModelCondition
