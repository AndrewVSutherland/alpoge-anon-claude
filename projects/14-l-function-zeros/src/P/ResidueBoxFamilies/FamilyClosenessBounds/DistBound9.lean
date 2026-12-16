module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound8
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem distBound_166 (hT : TendstoNhdsCondition sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hSubGt_4 : w.AtTopMeasureCondition sc Q (fun m μ => a m μ - θ))
    {minInProof_14 : NeZeroFamZModCellData w sc q (fun m μ => a m μ - θ)} {minInProof_12 : NeZeroFamZModCellData w sc q' (fun m μ => a m μ - θ)} (minInProof_15 : NeZeroSubmoduleZModData minInProof_14) (minInProof_13 : NeZeroSubmoduleZModData minInProof_12)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (aevalEqRange w.A.toGaussianGeometry 1 (minInProof_14.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X')) (minInProof_12.Y X') ≤ oneInProof sc 2 := by
  classical
  set P : MixedSampleSpace → ZMod q × ZMod q' := fun o => (Z o, X' o) with hP
  have hloc : Loc P := setoidInProof_19.1
  have hX' : IsUniformLocal X' := FamilyOperations.comapGt FamilyOperations.toFunInvFunMap P setoidInProof_19
  have hI : Indep Z X' := IsUniformLocal.pEqZero setoidInProof_19
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun p => (p.1 + ((p.2.val : ℕ) : ZMod q), p.2)
      invFun := fun p => (p.1 - ((p.2.val : ℕ) : ZMod q), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hf : ∀ X : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal X →
      IsUniformLocal fun o => (fun p : ZMod q × ZMod q' => p.1 + ((p.2.val : ℕ) : ZMod q)) (X o) := fun X hX =>
    FamilyOperations.comapGt FamilyOperations.toFunInvFunMap_2 _ (FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply e) X hX)
  let y : FamImpl w (ZMod q × ZMod q') := minInProof_14.toFamImpl.comapSubmodule (fun p => p.1 + ((p.2.val : ℕ) : ZMod q)) hf
  let y' : FamImpl w (ZMod q × ZMod q') := FamilyOperations.comapSubmodule Prod.snd FamilyOperations.toFunInvFunMap minInProof_12.toFamImpl
  have hu : SubmoduleMatrixSubmoduleSize ((FamilyOperations.distDistBound 1 Prod.snd (FamilyOperations.distDistBound 1 Prod.fst y)).Y P) :=
    IsFixedByStabilizer.impMono ((FamilyOperations.distDistBound 1 Prod.snd (FamilyOperations.distDistBound 1 Prod.fst y)).fix P setoidInProof_19) hloc
  have hu' : SubmoduleMatrixSubmoduleSize ((FamilyOperations.distDistBound 1 Prod.snd (FamilyOperations.distDistBound 1 Prod.fst y')).Y P) :=
    IsFixedByStabilizer.impMono ((FamilyOperations.distDistBound 1 Prod.snd (FamilyOperations.distDistBound 1 Prod.fst y')).fix P setoidInProof_19) hloc
  have hsplit := FamilyOperations.hZSubmoduleMatrixEq (w := w) (1 : ℝ≥0) (φ := Prod.fst) (ψ := Prod.snd)
    (fun a b h => by simpa using h) y' P setoidInProof_19 hI (x := 0) (x' := minInProof_12.Y X')
    (FamilyOperations.submoduleMatrix_41 _) (minInProof_12.fix X' hX') FamilyOperations.valueEqZero_85 (minInProof_12.mean X' hX')
    (by rw [ArithmeticProofFramework.RadialMetricAction.xIdentity]; rfl)
  have hR : aevalEqRange w.A.toGaussianGeometry 1 (minInProof_12.Y X' ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂
      (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X') = minInProof_12.Y X' := hsplit
  rw [← hR]
  have hc := ResidueFamilyEstimates.distBound_83 hq hQ hLogLePow_11 hT hSubGt_4 minInProof_15 minInProof_13 setoidInProof_19
  calc _ ≤ dist (minInProof_14.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂
          (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X')
        (minInProof_12.Y X' ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X') :=
        distBound_25 hu hu' 1
    _ ≤ dist (minInProof_14.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z)
        (minInProof_12.Y X' ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z) := ShareDistSmulTheory.distBound_17 _ _ _
    _ ≤ oneInProof sc 2 := by simpa only [one_smul] using hc

end ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory
