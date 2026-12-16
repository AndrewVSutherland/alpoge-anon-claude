module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def QuantitativeCondition (h : SubmoduleMaskElimMaskData L) (u : h.W.M.F) : Prop := ∃ x : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration ∧ h.W.F x = u

def ValuationSubringDistCondition (h : SubmoduleMaskElimMaskData L) : Prop :=
  ∀ (p : valuationSubringInProof L) (x x' : PartitionPath MixedAlphabetIndex), x.IsFinitelySupportedFiltration → x'.IsFinitelySupportedFiltration →
    dist ((h.surjectiveIffValuation p).isUnitIffEval (h.W.F x)) ((h.surjectiveIffValuation p).isUnitIffEval (h.W.F x')) = dist (h.W.F x).shiftByNegFirstMoment (h.W.F x').shiftByNegFirstMoment

theorem hxDistIdentity (h : SubmoduleMaskElimMaskData L) : ValuationSubringDistCondition h := fun p _ _ hx hx' =>
  h.distIdentity_22 p hx hx'

end ZeroFreeHalfPlane.Field.QuantitativeImpl
