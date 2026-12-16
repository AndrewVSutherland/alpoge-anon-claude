module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.GaloisGeometryBaseChange.ResidueStepBounds.ResSub

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

variable (ν : h.CharZeroInjectiveCondition) (s : Finset (valuationSubringInProof L)) (u : ∀ p : valuationSubringInProof L, (h.A.res p.1.P).M.F)

theorem measureInProof_4 : ∃ c : ℝ, ∀ algebraMapInProof ≥ c, h.LogPrimesLogCondition algebraMapInProof := by
  exact RedResTheory.measureInProof_4 h

end SubmoduleMaskElimMaskData

end ZeroFreeHalfPlane.Field
