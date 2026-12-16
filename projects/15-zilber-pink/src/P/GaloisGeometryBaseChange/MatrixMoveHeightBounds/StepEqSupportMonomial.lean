module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

theorem stepEqSupportMonomial {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : BinaryForms.Data M k) {q : K × K}
    (hq : q ≠ 0) (j : ℕ) :
    (D.saturatedFiltration.fiber q).step ((D.sumR : ℝ) - j) = (D.saturatedHullFamily (j + 1) (j + 1)).map (BinaryForms.monomialRow q (j + 1)) := by
  have hidx : D.sectionCoeffCountAt ((D.sumR : ℝ) - j) = j + 1 := by
    unfold BinaryForms.Data.sectionCoeffCountAt
    have hc : ⌈((D.sumR : ℝ) - (j : ℝ))⌉ = (D.sumR : ℤ) - j := by
      rw [show ((D.sumR : ℝ) - (j : ℝ)) = (((D.sumR : ℤ) - j : ℤ) : ℝ) by push_cast; ring]
      exact Int.ceil_intCast _
    rw [hc]
    omega
  change (D.saturatedHull (D.sectionCoeffCountAt ((D.sumR : ℝ) - j))).fiber q = _
  rw [D.isSaturatedIdentity _ hq, hidx]

end ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory
