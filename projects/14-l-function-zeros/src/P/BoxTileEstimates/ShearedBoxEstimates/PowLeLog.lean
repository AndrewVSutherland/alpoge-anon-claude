module
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem resEqZero_2 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (B : FamElimInrDepNilData) :
    w.A.reduceFiltration P (B.top w.A.toGaussianGeometry) ⊞₂ w.A.reduceFiltration P (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) = 0 := by
  have hZImpl : B.Is (Quotient.mk'' : MixedSampleSpace → Quotient B.existsArithmeticAbelianHeights) := Setoid.ker_mk_eq B.existsArithmeticAbelianHeights
  have htop : w.A.reduceFiltration P (B.top w.A.toGaussianGeometry) = B.top (w.A.res P) := by
    rw [hZImpl.top, resIdentity_4 P hZImpl.detLog, ← hZImpl.top]
  have hneg : w.A.reduceFiltration P (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) = B.existsCharZeroIsAlgClosed (w.A.res P) := by
    unfold FamElimInrDepNilData.existsCharZeroIsAlgClosed negCoordinateFiltration
    rw [resIdentity_7, ArithmeticGaussianGeometry.resIdentity_8 _ _ (submoduleCondition _)]
  rw [htop, hneg, boxMidIdentityEq]
  exact LevelLift.topEqZero (W := w.A.res P) B

theorem topIdentity_32 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (B : FamElimInrDepNilData) : radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) = radius (B.top w.A.toGaussianGeometry) := by
  have hnt : B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry ⊞₂ B.top w.A.toGaussianGeometry = 0 := LevelLift.topEqZero (W := w.A.toGaussianGeometry) B
  have hsq : radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ^ 2 + radius (B.top w.A.toGaussianGeometry) ^ 2 +
      2 * conePairing (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (B.top w.A.toGaussianGeometry) = 0 := by
    rw [← powEqMatrix, hnt, valueEqZero_8]
    ring
  have hip := matrixLeMul (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (B.top w.A.toGaussianGeometry)
  have hgeImpl : -(radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) * radius (B.top w.A.toGaussianGeometry)) ≤
      conePairing (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (B.top w.A.toGaussianGeometry) := by
    linarith [neg_abs_le (conePairing (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (B.top w.A.toGaussianGeometry))]
  have h1 : (radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) - radius (B.top w.A.toGaussianGeometry)) ^ 2 ≤ 0 := by nlinarith
  have h2 : radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) - radius (B.top w.A.toGaussianGeometry) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

theorem powLeLog_24 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (B : FamElimInrDepNilData) (Z : MixedSampleSpace → Γ)
    (hB : B.Is Z) (hZImpl : IsUniformLocal Z) (f : Γ → Δ) :
    radius (entropyFiltration w.A.toGaussianGeometry (fun o => f (Z o))) ^ 2 ≤ Real.log (Fintype.card Γ) := by
  have hloc : Loc Z := hB.detLog
  have hl : Loc (fun o => f (Z o)) := hloc.comp f
  calc radius (entropyFiltration w.A.toGaussianGeometry (fun o => f (Z o))) ^ 2 = H (fun o => f (Z o)) := radius_sq_entropyFiltration_eq_entropy hl
    _ ≤ H Z := logIdentityCardBoundLe hloc (ExportDependsOnTheory.dependsOnGt Z f)
    _ = Real.log (Fintype.card Γ) := hZImpl.H

end ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory
