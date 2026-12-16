module

public import P.GaloisReductionEstimates.EquivariantFamilies.ComapSubmodule
public import P.GaloisReductionEstimates.EquivariantFamilies.XIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.NeZeroMeanTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

variable {w : PairMemDomUpperData}

theorem indepIffRationalPointEq {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : FamImpl w Δ) (C : MixedSampleSpace → Γ) (Z : MixedSampleSpace → Δ)
    (hAddLeZ_2 : IsUniformLocal (pairVariables C Z)) (ρ : ℝ≥0) :
    projFixedByStabilizer Z (y.Y Z ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry C) = y.Y Z := by
  obtain ⟨hC, hZImpl, hIndepIff_55⟩ := indepIff.1 hAddLeZ_2
  exact MatrixDimDimData.RationalPointInProof.xIdentity_27 w.A hZImpl.1 hC.1 hIndepIff_55.symm (y.mean Z hZImpl) (y.fix Z hZImpl) ρ

end ArtinLSeries.NeZeroMeanTheory
