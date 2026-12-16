module

public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

def QuantitativeCondition (A : ArithmeticGaussianGeometry) (u : A.M.F) : Prop := ∃ x : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration ∧ A.F x = u

def ValuationSubringDistCondition (A : ArithmeticGaussianGeometry) : Prop :=
  ∀ (ℓ : Nat.Primes) (x x' : PartitionPath MixedAlphabetIndex), x.IsFinitelySupportedFiltration → x'.IsFinitelySupportedFiltration →
    dist ((A.pl ℓ).isUnitIffEval (A.F x)) ((A.pl ℓ).isUnitIffEval (A.F x')) = dist (A.F x).shiftByNegFirstMoment (A.F x').shiftByNegFirstMoment

end ZeroFreeHalfPlane
