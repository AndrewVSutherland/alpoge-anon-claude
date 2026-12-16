module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisTopTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L}

theorem matrixBound_97 (S : LamDenseIsDenseLamData h c p) (x y : h.W.M.F) : conePairing x y ≤ conePairing (S.polynomialIdentity x) (S.polynomialIdentity y) := by
  have hd := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 S x y
  have h0 : 0 ≤ dist (S.polynomialIdentity x) (S.polynomialIdentity y) := dist_nonneg
  have hsq : dist (S.polynomialIdentity x) (S.polynomialIdentity y) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ h0 hd 2
  simp only [conePairing, ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes S x, ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes S y]
  linarith

theorem matrixBound_105 (S : LamDenseIsDenseLamData h c p) (u v : h.W.M.F) :
    radius u ^ 2 + conePairing u v ≤ conePairing (S.polynomialIdentity (u ⊞₂ v)) (S.polynomialIdentity u) := by
  have h1 := matrixBound_97 S (u ⊞₂ v) u
  rw [ArithmeticProofFramework.RadialMetricAction.matrixIdentity (u ⊞₂ v) u, ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.matrixIdentity_31] at h1
  exact h1

end ArtinLSeries.LocalResolutionData.IsGaloisTopTheory

end
