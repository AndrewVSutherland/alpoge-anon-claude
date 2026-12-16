module

public import P.GaloisReductionEstimates.EquivariantFamilies.DistLeSqrt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.SqrtSqBTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0

variable (A : ArithmeticGaussianGeometry) {Γ Δ : Type}

theorem distLeMatrix_14 {U : MixedSampleSpace → Γ} {V : MixedSampleSpace → Δ} (hUV : Indep U V) (f : A.M.F) :
    dist ((f ⊞₂ entropyFiltration A.toGaussianGeometry U) ⊞₂ entropyFiltration A.toGaussianGeometry V) (f ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables U V)) ^ 2 ≤
      2 * conePairing (f ⊞₂ entropyFiltration A.toGaussianGeometry U) (entropyFiltration A.toGaussianGeometry V) - 2 * conePairing f (entropyFiltration A.toGaussianGeometry V) := by
  have hU : Loc U := hUV.1
  have hV : Loc V := hUV.2.1
  have hLocEqLocGt_3 : Loc (pairVariables U V) := AbsSubLeExpectEqSumDivCardTheory.locGt hU hV Prod.mk
  obtain ⟨hP, hP0⟩ := entropyFiltration_pair_and_orthogonal_of_indep (W := A.toGaussianGeometry) hUV
  have hSumMemRange : radius (entropyFiltration A.toGaussianGeometry (pairVariables U V)) ^ 2 = H U + H V := by
    rw [hP, powEqMatrix, radius_sq_entropyFiltration_eq_entropy hU, radius_sq_entropyFiltration_eq_entropy hV, hP0]; ring
  have hPU : conePairing (entropyFiltration A.toGaussianGeometry U) (entropyFiltration A.toGaussianGeometry (pairVariables U V)) = H U := by
    rw [matrixIdentity]; exact conePairing_eq_entropy_of_isDeterminedBy hLocEqLocGt_3 (submoduleInjective _ _)
  have hIntermediateFieldIdentity : conePairing (entropyFiltration A.toGaussianGeometry V) (entropyFiltration A.toGaussianGeometry (pairVariables U V)) = H V := by
    rw [matrixIdentity]; exact conePairing_eq_entropy_of_isDeterminedBy hLocEqLocGt_3 (submoduleInjective_2 _ _)
  have e1 := integrableOnEqIoi ((f ⊞₂ entropyFiltration A.toGaussianGeometry U) ⊞₂ entropyFiltration A.toGaussianGeometry V)
    (f ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables U V))
  have e2 := powEqMatrix (f ⊞₂ entropyFiltration A.toGaussianGeometry U) (entropyFiltration A.toGaussianGeometry V)
  have e3Impl := powEqMatrix f (entropyFiltration A.toGaussianGeometry U)
  have e4 := powEqMatrix f (entropyFiltration A.toGaussianGeometry (pairVariables U V))
  have e6 := radius_sq_entropyFiltration_eq_entropy (W := A.toGaussianGeometry) hU
  have e7Impl := radius_sq_entropyFiltration_eq_entropy (W := A.toGaussianGeometry) hV
  have i1Impl := matrixBound (f ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables U V)) (f ⊞₂ entropyFiltration A.toGaussianGeometry U) (entropyFiltration A.toGaussianGeometry V)
  have i2Impl := matrixBound (f ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables U V)) f (entropyFiltration A.toGaussianGeometry U)
  have i3Impl := matrixBound (entropyFiltration A.toGaussianGeometry U) f (entropyFiltration A.toGaussianGeometry (pairVariables U V))
  have i4Impl := matrixBound (entropyFiltration A.toGaussianGeometry V) f (entropyFiltration A.toGaussianGeometry (pairVariables U V))
  have powBoundInProof_12 := ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.matrixIdentity_31 f (entropyFiltration A.toGaussianGeometry (pairVariables U V))
  have c1 := matrixIdentity ((f ⊞₂ entropyFiltration A.toGaussianGeometry U) ⊞₂ entropyFiltration A.toGaussianGeometry V) (f ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables U V))
  have c2 := matrixIdentity (f ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables U V)) f
  have c3Impl := matrixIdentity (f ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables U V)) (entropyFiltration A.toGaussianGeometry U)
  have ofNatCond := matrixIdentity (f ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables U V)) (entropyFiltration A.toGaussianGeometry V)
  have ofNatCond_2 := matrixIdentity (f ⊞₂ entropyFiltration A.toGaussianGeometry U) (entropyFiltration A.toGaussianGeometry V)
  have dvdRflAlg := matrixIdentity f (entropyFiltration A.toGaussianGeometry U)
  have dvdRflMk := matrixIdentity f (entropyFiltration A.toGaussianGeometry V)
  have htFinrankBound := matrixIdentity f (entropyFiltration A.toGaussianGeometry (pairVariables U V))
  nlinarith

end ArtinLSeries.MatrixDimDimData.SqrtSqBTheory
