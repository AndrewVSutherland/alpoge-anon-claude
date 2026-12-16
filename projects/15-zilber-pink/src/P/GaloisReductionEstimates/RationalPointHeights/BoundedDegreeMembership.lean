module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.GaloisReductionEstimates.LiftingModels.Height
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def boundedDegreeMembership {h : SubmoduleMaskElimMaskData L} (ν : h.CharZeroInjectiveCondition) (y : h.W.M.F) : ℝ :=
  ∑ p ∈ ν.supp, h.logCard p * (h.surjectiveIffValuation p).b y (ν.n p)

end ZeroFreeHalfPlane.Field.QuantitativeImpl
