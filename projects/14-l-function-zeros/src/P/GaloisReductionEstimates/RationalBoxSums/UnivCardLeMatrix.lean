module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound2
import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.CardNeZeroArbitraryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations

theorem univCardLeMatrix {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] (y : FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    radius ((FamilyOperations.univCard 1 y).Y X) ^ 2 ≤ conePairing (y.Y X) ((FamilyOperations.univCard 1 y).Y X) := by
  show radius (aevalEqRange w.A.toGaussianGeometry 1 (y.Y X)) ^ 2 ≤ conePairing (y.Y X) (aevalEqRange w.A.toGaussianGeometry 1 (y.Y X))
  have hfX : IsFixedByStabilizer X (y.Y X) := y.fix X hX
  obtain ⟨B, hB⟩ := IndepIsDenseTheory.existsIndRangeIdentity hX
  have hfw : IsFixedByStabilizer X (aevalEqRange w.A.toGaussianGeometry 1 (y.Y X)) := submoduleMatrix_35 hX.1 hfX 1
  have hSubmoduleMatrixIdentity_37 : SubmoduleMatrixSubmoduleSize (aevalEqRange w.A.toGaussianGeometry 1 (y.Y X)) := IsFixedByStabilizer.impMono hfw hX.1
  have hpc := projIdentity (submoduleMatrixIsClosed X).1 (submoduleMatrixIsClosed X).2 (y.Y X ⊞₂ (1 : ℝ≥0) • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)
  have hw2Impl : conePairing (y.Y X ⊞₂ (1 : ℝ≥0) • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (aevalEqRange w.A.toGaussianGeometry 1 (y.Y X)) =
      radius (aevalEqRange w.A.toGaussianGeometry 1 (y.Y X)) ^ 2 := by
    rw [iocIdentity hB hfX 1]
    exact hpc.2.1
  have hopImpl : B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry ⊞₂ B.top w.A.toGaussianGeometry = 0 := by
    rw [boxMidIdentityEq]
    exact FamElimInrDepNilData.topInProof B
  have hp : IdealIndRenameBindData (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (B.top w.A.toGaussianGeometry) (y.Y X) := by
    have h := LevelLift.topInProof_4 (W := w.A.toGaussianGeometry) (LevelLift.subringInProof_29 hB hfX)
    show _ + _ = 0
    exact (add_comm _ _).trans h
  have hsplit := (IdealIndRenameBindData.addIdentity_25 hopImpl hp 0 1).2
  rw [zero_add, RadialMetricAction.valueEqZero_3, RadialMetricAction.boxEqTop] at hsplit
  have hValueNonneg_100 : 0 ≤ conePairing (entropyFiltration w.A.toGaussianGeometry X) (aevalEqRange w.A.toGaussianGeometry 1 (y.Y X)) := by
    haveI : Nonempty Γ := ⟨X (Classical.arbitrary MixedSampleSpace)⟩
    haveI : NeZero (Fintype.card Γ) := ⟨Fintype.card_ne_zero⟩
    let e : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
    have hX' : IsUniformLocal (e ∘ X) := IsUniformLocal.comp hX (ResidueGeometry.uniqueApplySymmApply e)
    have hF : entropyFiltration w.A.toGaussianGeometry X = entropyFiltration w.A.toGaussianGeometry (e ∘ X) :=
      leAntisymmSetoidBoundEq (fun ω ω' h => e.injective h) (fun ω ω' h => by simp only [Function.comp_apply, h])
    rw [hF]
    exact matrixNonneg submoduleInProof_64 submoduleInProof_68 hX' hSubmoduleMatrixIdentity_37
  have hb := matrixBound (aevalEqRange w.A.toGaussianGeometry 1 (y.Y X)) (y.Y X ⊞₂ (1 : ℝ≥0) • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)
    ((1 : ℝ≥0) • B.top w.A.toGaussianGeometry)
  rw [hsplit, matrixIdentity _ (y.Y X ⊞₂ (1 : ℝ≥0) • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry), hw2Impl,
    matrixIdentity _ ((1 : ℝ≥0) • B.top w.A.toGaussianGeometry), matrixIdentity_4, FamElimInrDepNilData.Is.top (W := w.A.toGaussianGeometry) hB,
    matrixIdentity _ (y.Y X)] at hb
  nlinarith [mul_nonneg (1 : ℝ≥0).coe_nonneg hValueNonneg_100]

end ArtinLSeries.Filter.CardNeZeroArbitraryTheory
