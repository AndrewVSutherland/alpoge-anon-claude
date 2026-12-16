module

public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound2
public import P.GaloisReductionEstimates.CoordinateRenamings.ValuationSubringDistCondition
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.GaloisReductionEstimates.CoordinateRenamings.ValueNonpos2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

variable {A : ArithmeticGaussianGeometry} {Γ Δ : Type}

theorem valueEqZero_131 (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : Indep Z Z')
    {p : PartitionPath MixedAlphabetIndex} (hp : p.IsFinitelySupportedFiltration) (hu : IsFixedByStabilizer Z (A.F p)) {x : A.M.F} (hx : IsFixedByStabilizer Z' x) (hx0 : x.firstMoment = 0) :
    polynomialMvPolynomial_2 (A.pl ℓ) (A.F p) x = 0 := by
  have hu0 : (A.F p).firstMoment = 0 := (A.toGaussianGeometry.normIdentity hp).1
  have hip : conePairing (A.F p) x = 0 := matrixEqZero_3 hZImpl (matrixCondition_6 hp) hu hx
  have hnn := valueNonneg_28 (A.pl ℓ) hu0 hx0
  have hb := valueNonpos_3 hI ℓ hZImpl hp hu hx hx0
  unfold polynomialMvPolynomial_2 at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem matrixBound_13 (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : Indep Z Z')
    {p : PartitionPath MixedAlphabetIndex} (hp : p.IsFinitelySupportedFiltration) (hu : IsFixedByStabilizer Z (A.F p)) {x : A.M.F} (hx : IsFixedByStabilizer Z' x) (hx0 : x.firstMoment = 0)
    {y : A.M.F} (hy : y.firstMoment = 0) :
    (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval x) + conePairing y (A.F p) ≤ (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval (x ⊞₂ A.F p)) := by
  have hd := valueEqZero_131 hI ℓ hZImpl hp hu hx hx0
  have h := matrixBound_12 (A.pl ℓ) hy hx0 (A.toGaussianGeometry.normIdentity hp).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end ZeroFreeHalfPlane
