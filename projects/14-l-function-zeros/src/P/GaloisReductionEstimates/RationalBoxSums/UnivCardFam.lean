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
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory.TsubLeTsubRightTsubLeSelfTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ]

theorem projIdentitySubmoduleMatrixEq_2 (Z : MixedSampleSpace → Γ) (c : ℝ≥0) (z : w.A.M.F) : projFixedByStabilizer Z (c • z) = c • projFixedByStabilizer Z z := by
  have hp := projIdentity (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 z
  have hp1 : IsFixedByStabilizer Z (projFixedByStabilizer Z z) := hp.1
  have hp2 : conePairing z (projFixedByStabilizer Z z) = radius (projFixedByStabilizer Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, IsFixedByStabilizer Z u → conePairing z u ≤ conePairing (projFixedByStabilizer Z z) u := fun u hu => hp.2.2.1 u hu
  refine DependsOnIndATheory.projEqU (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 ((submoduleMatrixIsClosed Z).1.smul c _ hp1)
    (fun v hvImpl => ?_) ?_
  · rw [RadialMetricAction.matrixIdentity_4, RadialMetricAction.matrixIdentity_4]
    exact mul_le_mul_of_nonneg_left (hp3 v hvImpl) (NNReal.coe_nonneg c)
  · rw [RadialMetricAction.valuationIdentity_3, RadialMetricAction.matrixIdentity_9, hp2]
    exact le_of_eq (by ring)

theorem mulIdentity_1411 {X : MixedSampleSpace → Γ} (hX : IsUniformLocal X) {u : w.A.M.F} (hu : IsFixedByStabilizer X u) (θ c : ℝ≥0) :
    aevalEqRange w.A.toGaussianGeometry (c * θ) (c • u) = c • aevalEqRange w.A.toGaussianGeometry θ u := by
  obtain ⟨B, hB⟩ := IndepIsDenseTheory.existsIndRangeIdentity hX
  have hcu : IsFixedByStabilizer X (c • u) := (submoduleMatrixIsClosed X).1.smul c _ hu
  rw [iocIdentity hB hcu (c * θ), iocIdentity hB hu θ, mul_smul, ← RadialMetricAction.boxIdentity, projIdentitySubmoduleMatrixEq_2]

theorem univCardFam (c θ : ℝ≥0) (y : FamImpl w Γ) :
    CondSuccCondition (univCard (c * θ) (FamImpl.smul c y)) (FamImpl.smul c (univCard θ y)) 0 := by
  intro X hX
  show dist (aevalEqRange w.A.toGaussianGeometry (c * θ) (c • y.Y X)) (c • aevalEqRange w.A.toGaussianGeometry θ (y.Y X)) ≤ 0
  rw [mulIdentity_1411 hX (y.fix X hX) θ c, dist_self]

end ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory.TsubLeTsubRightTsubLeSelfTheory
