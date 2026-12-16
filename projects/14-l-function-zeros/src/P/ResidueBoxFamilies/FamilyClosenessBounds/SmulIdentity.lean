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

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FamilyOperations

variable {Γ Θ carrierInProof : Type} [Fintype Γ] [Fintype Θ] [Fintype carrierInProof]

private theorem projIdentitySubmoduleMatrixEq (Z : MixedSampleSpace → Γ) (c : ℝ≥0) (z : w.A.M.F) : projFixedByStabilizer Z (c • z) = c • projFixedByStabilizer Z z := by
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

private theorem mulIdentity_1093 {X : MixedSampleSpace → Γ} (hX : IsUniformLocal X) {u : w.A.M.F} (hu : IsFixedByStabilizer X u) (θ c : ℝ≥0) :
    aevalEqRange w.A.toGaussianGeometry (c * θ) (c • u) = c • aevalEqRange w.A.toGaussianGeometry θ u := by
  obtain ⟨B, hB⟩ := IndepIsDenseTheory.existsIndRangeIdentity hX
  have hcu : IsFixedByStabilizer X (c • u) := (submoduleMatrixIsClosed X).1.smul c _ hu
  rw [iocIdentity hB hcu (c * θ), iocIdentity hB hu θ, mul_smul, ← RadialMetricAction.boxIdentity, projIdentitySubmoduleMatrixEq]

private theorem vIdentity_38 (θ : ℝ≥0) {X : MixedSampleSpace → Γ} (hX : IsUniformLocal X) {v : w.A.M.F} (hvImpl : IsFixedByStabilizer X v) :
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

private theorem matrixIdentityGt_5 {φ : Γ → Θ} {ψ : Γ → carrierInProof} (hinj : Function.Injective fun a => (φ a, ψ a))
    (X : MixedSampleSpace → Γ) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    entropyFiltration w.A.toGaussianGeometry (fun o => φ (X o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => ψ (X o)) =
      entropyFiltration w.A.toGaussianGeometry X := by
  rw [← (entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.toGaussianGeometry) hI).1]
  exact leAntisymmSetoidBoundEq
    (fun ω ω' e => by
      show (φ (X ω), ψ (X ω)) = (φ (X ω'), ψ (X ω'))
      rw [e])
    (fun ω ω' e => hinj e)

theorem hZSubmoduleMatrixEq (ρ : ℝ≥0) {φ : Γ → Θ} {ψ : Γ → carrierInProof} (hinj : Function.Injective fun a => (φ a, ψ a))
    (y : FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o)))
    {x x' : w.A.M.F} (hx : IsFixedByStabilizer (fun o => φ (X o)) x) (hx' : IsFixedByStabilizer (fun o => ψ (X o)) x') (hm : x.firstMoment = 0)
    (hm' : x'.firstMoment = 0) (hy : y.Y X = x ⊞₂ x') : (toExtLeMatrix ρ φ ψ y).Y X = y.Y X := by
  have hZImpl := hI.1
  have hZ' := hI.2.1
  have hF : IsFixedByStabilizer (fun o => φ (X o)) (ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) :=
    (submoduleMatrixIsClosed _).1.smul ρ _ (submoduleMatrix_3 hZImpl)
  have hF' : IsFixedByStabilizer (fun o => ψ (X o)) (ρ • entropyFiltration w.A.toGaussianGeometry fun o => ψ (X o)) :=
    (submoduleMatrixIsClosed _).1.smul ρ _ (submoduleMatrix_3 hZ')
  have isHomogeneousGt : IsPolarToInvariants (ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) :=
    (matrixCondition_4 w.A.prod (valueEqZero_63 _ hZImpl)).smul ρ
  have hnx : IsPolarToInvariants x := matrixCondition_4 w.A.prod hm
  have hMatrixConditionIdentity_19 : IsPolarToInvariants (x ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) :=
    matrixCondition_4 w.A.prod (by rw [L2Filtration.addIdentity, hm, isHomogeneousGt.eNNRealLeBall, add_zero])
  have hn0Impl : IsPolarToInvariants (0 : w.A.M.F) := matrixCondition_4 w.A.prod valueEqZero_85
  have hMatrixConditionEqBy_12 : IsPolarToInvariants ((x ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) ⊞₂ 0) := by
    rw [RadialMetricAction.boxEqTop]; exact hMatrixConditionIdentity_19
  have e1 := (distIdentity_2 hI hnx isHomogeneousGt hMatrixConditionIdentity_19 hx hF hx' (submoduleMatrixIsClosed _).1.zero).2.2
  simp only [RadialMetricAction.boxEqTop] at e1
  have e2 := (distIdentity_2 hI hMatrixConditionIdentity_19 hn0Impl hMatrixConditionEqBy_12 ((submoduleMatrixIsClosed _).1.box _ hx _ hF) (submoduleMatrixIsClosed _).1.zero hx'
    hF').2.2
  simp only [RadialMetricAction.xIdentity, RadialMetricAction.boxEqTop] at e2
  have e3Impl := (distIdentity_2 hI hnx isHomogeneousGt hMatrixConditionIdentity_19 hx hF hx' hF').2.2
  have hvImpl : IsFixedByStabilizer X (x ⊞₂ x') := by rw [← hy]; exact y.fix X hX
  show aevalEqRange w.A.toGaussianGeometry ρ ((y.Y X ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) ⊞₂
    ρ • entropyFiltration w.A.toGaussianGeometry fun o => ψ (X o)) = y.Y X
  rw [hy, e1, e2, ← e3Impl, ← RadialMetricAction.boxIdentity, matrixIdentityGt_5 hinj X hI]
  exact vIdentity_38 ρ hX hvImpl

theorem aevalIffEqZero_4 (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → carrierInProof) (hinj : Function.Injective fun a => (φ a, ψ a))
    (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    (toExtLeMatrix ρ φ ψ (aevalIff : FamImpl w Γ)).Y X = 0 := by
  show aevalEqRange w.A.toGaussianGeometry ρ (((0 : w.A.M.F) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) ⊞₂
    ρ • entropyFiltration w.A.toGaussianGeometry fun o => ψ (X o)) = 0
  rw [RadialMetricAction.xIdentity, ← RadialMetricAction.boxIdentity, matrixIdentityGt_5 hinj X hI]
  have h := vIdentity_38 ρ hX ((submoduleMatrixIsClosed X).1.zero : IsFixedByStabilizer X (0 : w.A.M.F))
  rwa [RadialMetricAction.xIdentity] at h

theorem submoduleMatrixFixLe (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → carrierInProof) (hinj : Function.Injective fun a => (φ a, ψ a))
    (y : FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    radius ((toExtLeMatrix ρ φ ψ y).Y X) ≤ radius (y.Y X) := by
  set a := ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)
  set b := ρ • entropyFiltration w.A.toGaussianGeometry fun o => ψ (X o)
  have hu : IsFixedByStabilizer X ((y.Y X ⊞₂ a) ⊞₂ b) := (distDistBound ρ ψ (distDistBound ρ φ y)).fix X hX
  have hu0 : IsFixedByStabilizer X (((0 : w.A.M.F) ⊞₂ a) ⊞₂ b) := (distDistBound ρ ψ (distDistBound ρ φ (aevalIff : FamImpl w Γ))).fix X hX
  have h0 : aevalEqRange w.A.toGaussianGeometry ρ (((0 : w.A.M.F) ⊞₂ a) ⊞₂ b) = 0 := aevalIffEqZero_4 ρ φ ψ hinj X hX hI
  have hl := distBound_25 (W := w.A.toGaussianGeometry) (hu.impMono hX.1) (hu0.impMono hX.1) ρ
  rw [h0] at hl
  have hd1Impl := RadialMetricAction.distBound (y.Y X ⊞₂ a) b ((0 : w.A.M.F) ⊞₂ a) b
  have hd2Impl := RadialMetricAction.distBound (y.Y X) a 0 a
  rw [dist_self, add_zero] at hd1Impl hd2Impl
  exact hl.trans (hd1Impl.trans hd2Impl)

theorem smulIdentity_6 (ρ c : ℝ≥0) (hc : 0 < c) (φ : Γ → Θ) (ψ : Γ → carrierInProof) (y : FamImpl w Γ) (X : MixedSampleSpace → Γ)
    (hX : IsUniformLocal X) : (toExtLeMatrix (c * ρ) φ ψ (y.smul c)).Y X = c • (toExtLeMatrix ρ φ ψ y).Y X := by
  show aevalEqRange w.A.toGaussianGeometry (c * ρ) ((c • y.Y X ⊞₂ (c * ρ) • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) ⊞₂
      (c * ρ) • entropyFiltration w.A.toGaussianGeometry fun o => ψ (X o)) =
    c • aevalEqRange w.A.toGaussianGeometry ρ ((y.Y X ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) ⊞₂
      ρ • entropyFiltration w.A.toGaussianGeometry fun o => ψ (X o))
  rw [mul_smul, mul_smul, ← RadialMetricAction.boxIdentity, ← RadialMetricAction.boxIdentity]
  exact mulIdentity_1093 hX ((distDistBound ρ ψ (distDistBound ρ φ y)).fix X hX) ρ c

end FamilyOperations

end ArtinLSeries
