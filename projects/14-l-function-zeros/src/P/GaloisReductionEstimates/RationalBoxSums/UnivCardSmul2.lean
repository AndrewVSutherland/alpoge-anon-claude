module
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup
import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.FixBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private theorem vIdentity_38 {Γ : Type} [Fintype Γ] (θ : ℝ≥0) {X : MixedSampleSpace → Γ} (hX : IsUniformLocal X)
    {v : w.A.M.F} (hvImpl : IsFixedByStabilizer X v) :
    aevalEqRange w.A.toGaussianGeometry θ (v ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X) = v := by
  obtain ⟨B, hB⟩ := IndepIsDenseTheory.existsIndRangeIdentity hX
  have hFMemIntermediateField : IsFixedByStabilizer X (θ • entropyFiltration w.A.toGaussianGeometry X) := (submoduleMatrixIsClosed X).1.smul θ _ (submoduleMatrix_3 hX.1)
  have hu : IsFixedByStabilizer X (v ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X) := (submoduleMatrixIsClosed X).1.box _ hvImpl _ hFMemIntermediateField
  rw [iocIdentity hB hu θ, ← FamElimInrDepNilData.Is.top (W := w.A.toGaussianGeometry) hB]
  have hopImpl : B.top w.A.toGaussianGeometry ⊞₂ B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry = 0 := FamElimInrDepNilData.topInProof B
  have hp : IdealIndRenameBindData (B.top w.A.toGaussianGeometry) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) v :=
    LevelLift.topInProof_4 (LevelLift.subringInProof_29 hB hvImpl)
  have h1 := (IdealIndRenameBindData.addIdentity_25 hopImpl hp 0 θ).2
  rw [zero_add, RadialMetricAction.valueEqZero_3, RadialMetricAction.boxEqTop] at h1
  rw [h1]
  exact DependsOnIndATheory.projEqU (submoduleMatrixIsClosed X).1 (submoduleMatrixIsClosed X).2 hvImpl (fun v _ => le_rfl) (matrixEqPow _).ge

theorem univCardSmul {Γ : Type} [Fintype Γ] (y : FamImpl w Γ) (K : ℝ≥0) :
    FamilyOperations.CondSuccCondition (FamilyOperations.univCard K (FamilyOperations.add (y.smul K) (FamImpl.filterLocal K))) (y.smul K) 0 := by
  intro X hX
  have hvImpl : IsFixedByStabilizer X ((y.smul K).Y X) := (y.smul K).fix X hX
  have h : (FamilyOperations.univCard K (FamilyOperations.add (y.smul K) (FamImpl.filterLocal K))).Y X = (y.smul K).Y X :=
    vIdentity_38 K hX hvImpl
  rw [h, dist_self]

end ArtinLSeries.Filter.FixBoxTheory
