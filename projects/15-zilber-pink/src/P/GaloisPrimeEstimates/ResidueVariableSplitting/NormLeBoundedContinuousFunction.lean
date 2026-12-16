module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

def suppLog_2 {A : ArithmeticGaussianGeometry} (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition A) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * dist (ν.n ℓ) L2Point.o

def boundedDegreeMembership {A : ArithmeticGaussianGeometry} (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition A) (y : A.M.F) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)

def binEntropyBound (τ T : ℝ) : ℝ := √(Real.binEntropy τ + τ * T)

def normLeBoundedContinuousFunction {K : Type} [Field K] (W : GaussianGeometry K) {ι : Type} [Fintype ι] {Γ : ι → Type} (Z : ∀ j, MixedSampleSpace → Γ j)
    (t : ι → ℝ≥0) : W.M.F :=
  boxSum Finset.univ fun j => t j • entropyFiltration W (Z j)

end ZeroFreeHalfPlane
