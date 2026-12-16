module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.GaussianGeometryIsDense
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.Framework.SubmoduleSystems.CAT0Geometry.RadialMetricAction
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.CommuteMvPolynomialCondition
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.ResidueGeometry.FiltrationSystems.Shift

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArtinLSeries.IsSaturatedImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {Γ : Type}

private theorem valueEqZero_929 {B : FamElimInrDepNilData} {X : MixedSampleSpace → Γ} (hB : B.Is X) : entropyFiltration W X ⊞₂ B.existsCharZeroIsAlgClosed W = 0 := by
  rw [← FamElimInrDepNilData.Is.top (W := W) hB, boxMidIdentityEq]
  exact LevelLift.topEqZero B

theorem topSubring {B : FamElimInrDepNilData} {X : MixedSampleSpace → Γ} (hB : B.Is X) {y : W.M.F} (hy : IsFixedByStabilizer X y) :
    IdealIndRenameBindData (entropyFiltration W X) (B.existsCharZeroIsAlgClosed W) y := by
  have h := LevelLift.topInProof_4 (W := W) (LevelLift.subringInProof_29 hB hy)
  rwa [FamElimInrDepNilData.Is.top (W := W) hB] at h

theorem topLam {B : FamElimInrDepNilData} {X : MixedSampleSpace → Γ} (hB : B.Is X) {y : W.M.F} (hy : B.subalgebraMvPolynomial W y) :
    IdealIndRenameBindData (entropyFiltration W X) (B.existsCharZeroIsAlgClosed W) y := by
  have h := (L2Filtration.IsOpposite.iffStepAddComm (FamElimInrDepNilData.topInProof (W := W) B)).1 (FamElimInrDepNilData.lamInProof_4 hy)
  rwa [FamElimInrDepNilData.Is.top (W := W) hB] at h

theorem addBound_48 {B : FamElimInrDepNilData} {X : MixedSampleSpace → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : IdealIndRenameBindData (entropyFiltration W X) (B.existsCharZeroIsAlgClosed W) α) (hβ : IdealIndRenameBindData (entropyFiltration W X) (B.existsCharZeroIsAlgClosed W) β) :
    IdealIndRenameBindData (entropyFiltration W X) (B.existsCharZeroIsAlgClosed W) (α ⊞₂ β) := by
  exact IdealIndRenameBindData.box (valueEqZero_929 hB) hα hβ

theorem matrixIdentity_502 {B : FamElimInrDepNilData} {X : MixedSampleSpace → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : IdealIndRenameBindData (entropyFiltration W X) (B.existsCharZeroIsAlgClosed W) α) (hβ : IdealIndRenameBindData (entropyFiltration W X) (B.existsCharZeroIsAlgClosed W) β) (t : ℝ≥0) :
    conePairing α (β ⊞₂ t • entropyFiltration W X) = conePairing α β + t * conePairing α (entropyFiltration W X) := by
  exact IdealIndRenameBindData.matrixIdentity_483 (valueEqZero_929 hB) hβ hα t

theorem distIdentity_124 {B : FamElimInrDepNilData} {X : MixedSampleSpace → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : IdealIndRenameBindData (entropyFiltration W X) (B.existsCharZeroIsAlgClosed W) α) (hβ : IdealIndRenameBindData (entropyFiltration W X) (B.existsCharZeroIsAlgClosed W) β) (t : ℝ≥0) :
    dist (α ⊞₂ t • entropyFiltration W X) (β ⊞₂ t • entropyFiltration W X) = dist α β := by
  exact IdealIndRenameBindData.distBound (valueEqZero_12 (valueEqZero_929 hB) t) (hα.stepCondition t) (hβ.stepCondition t)

end ArtinLSeries.IsSaturatedImpl
