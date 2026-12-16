module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.ErrBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArakelovDegree
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem atTopInProof_15 : ∀ᶠ C in atTop, d.IsCoprimeMassCondition C := by
  obtain ⟨C₀, gam, h₀⟩ := (d.atTopInProof_5.and (eventually_ge_atTop (0 : ℝ))).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨ArithmeticGaussianGeometry.massInProof E.toData E.fin (ResTrivTheory.zModNeZero_3 ℚ hp),
    ResTrivTheory.errBound d E h₀ gam hC hp⟩

end ArakelovDegree
end ArithmeticProofFramework
