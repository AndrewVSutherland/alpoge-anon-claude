module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.GaussianGeometryIsDense
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ : Type}

theorem Loc.existsElimInrSubring {Z : MixedSampleSpace → Γ} (h : Loc Z) : ∃ I, SamplePartition.IsSupportedOn (Setoid.ker Z) I :=
  h.imp fun _ => dependsOnIffElimInr.mp

theorem setoidBound_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : IsDeterminedBy Z' Z) :
    Setoid.ker Z ≤ Setoid.ker Z' := fun ω ω' => h ω ω'

theorem setoidIdentity_9 (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) :
    Setoid.ker (pairVariables Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => by simp [Setoid.inf_iff_and, Prod.ext_iff]

theorem partitionEntropy_ker_eq_entropy {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : SamplePartition.IsSupportedOn (Setoid.ker Z) I) :
    partitionEntropy I (Setoid.ker Z) = H Z := (setoidIdentity_13 (dependsOnIffElimInr.mpr h)).symm

theorem moveIdentity_2 (g : mixedRenamingGroup) {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : g • W.F x = W.F (x.move g.1) :=
  GaussianGeometry.moveIdentity _ g h

theorem setoidKer {Z : MixedSampleSpace → Γ} (h : Loc Z) : (PartitionPath.F (Setoid.ker Z)).IsFinitelySupportedFiltration :=
  (Loc.existsElimInrSubring h).imp fun _ => PartitionPath.zeroLeOneMove

theorem locIdentity (g : mixedRenamingGroup) {Z : MixedSampleSpace → Γ} (h : Loc Z) : g • entropyFiltration W Z = entropyFiltration W (moveVar g Z) := by
  rw [entropyFiltration, entropyFiltration, moveIdentity_2 g (setoidKer h), PartitionPath.moveIdentity_6, setoidEqElimInr]

theorem leAntisymmSetoidBoundEq {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : IsDeterminedBy Z Z') (h' : IsDeterminedBy Z' Z) :
    entropyFiltration W Z = entropyFiltration W Z' := by rw [entropyFiltration, entropyFiltration, le_antisymm (setoidBound_2 h') (setoidBound_2 h)]

theorem submoduleMatrix_3 {Z : MixedSampleSpace → Γ} (h : Loc Z) : IsFixedByStabilizer Z (entropyFiltration W Z) := fun g hg => by rw [locIdentity g h, hg]

theorem eqvSubmodule [Fintype Γ] : Eqv (entropyFiltration W : (MixedSampleSpace → Γ) → W.M.F) := fun g _ hE => locIdentity g hE.1

theorem valueEqZero_20 (c : Γ) : entropyFiltration W (fun _ => c) = 0 := by
  rw [entropyFiltration, show Setoid.ker (fun _ : MixedSampleSpace => c) = ⊤ from eq_top_iff.2 fun _ _ _ => rfl]; exact W.valueEqZero_25

theorem conePairing_eq_entropy_of_isDeterminedBy {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) :
    conePairing (entropyFiltration W Z) (entropyFiltration W Z') = H Z' := by
  obtain ⟨I, hI⟩ := Loc.existsElimInrSubring h
  obtain ⟨hc, hi⟩ := PartitionPath.valuationBoundIdentity_5 hI (setoidBound_2 h')
  rw [entropyFiltration, entropyFiltration, W.matrixIdentity_249 hc, hi, partitionEntropy_ker_eq_entropy (le_trans hI (setoidBound_2 h'))]

theorem radius_sq_entropyFiltration_eq_entropy {Z : MixedSampleSpace → Γ} (h : Loc Z) : radius (entropyFiltration W Z) ^ 2 = H Z :=
  (RadialMetricAction.matrixEqPow _).symm.trans (conePairing_eq_entropy_of_isDeterminedBy h fun _ _ e => e)

private theorem existsElimInrSubring_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I, SamplePartition.IsSupportedOn (Setoid.ker Z) I ∧ SamplePartition.IsSupportedOn (Setoid.ker Z') I ∧
      SamplePartition.IsSupportedOn (Setoid.ker (pairVariables Z Z')) I :=
  (Loc.existsElimInrSubring (h.evalEqZero h')).imp fun _ hI =>
    ⟨le_trans hI (setoidBound_2 (ExportDependsOnTheory.submoduleInjective Z Z')),
      le_trans hI (setoidBound_2 (ExportDependsOnTheory.submoduleInjective_2 Z Z')), hI⟩

theorem rankMeasure_entropyFiltration_eq_gaussian {Z : MixedSampleSpace → Γ} (h : Loc Z) :
    (entropyFiltration W Z).rankMeasure = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine L2Filtration.measureExtOfIciEq _ fun a => ?_
  show _ = FiniteMassSubmoduleSystem.rank _
  rw [← radius_sq_entropyFiltration_eq_entropy (W := W) h, entropyFiltration, (W.normIdentity (setoidKer h)).2, W.stepEqNorm (setoidKer h), gaussianRealReal,
    show {z : ℝ | a ≤ (PartitionPath.F (Setoid.ker Z)).norm * z} =
      ((PartitionPath.F (Setoid.ker Z)).norm * ·) ⁻¹' Set.Ici a from rfl,
    ← map_measureReal_apply (measurable_const_mul _) measurableSet_Ici,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 2; ext; simp [sq_nonneg]

theorem distEqSub_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) :
    dist (entropyFiltration W Z) (entropyFiltration W Z') ^ 2 = H Z - H Z' := by
  have hip := conePairing_eq_entropy_of_isDeterminedBy (W := W) h h'
  unfold RadialMetricAction.conePairing at hip; rw [radius_sq_entropyFiltration_eq_entropy h, radius_sq_entropyFiltration_eq_entropy (h.rootSharpMordellConjecture h')] at hip; linarith

theorem dist_entropyFiltration_le_sqrt_condEntropy_add {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (entropyFiltration W Z) (entropyFiltration W Z') ≤ √(H (pairVariables Z Z') - H Z') + √(H (pairVariables Z Z') - H Z) := by
  obtain ⟨I, h₁, h₂, h₃⟩ := existsElimInrSubring_2 h h'
  have e := W.distLeReal h₁ h₂
  rwa [← setoidIdentity_9, partitionEntropy_ker_eq_entropy h₁, partitionEntropy_ker_eq_entropy h₂, partitionEntropy_ker_eq_entropy h₃] at e

theorem entropyFiltration_pair_and_orthogonal_of_indep {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') :
    entropyFiltration W (pairVariables Z Z') = entropyFiltration W Z ⊞₂ entropyFiltration W Z' ∧ conePairing (entropyFiltration W Z) (entropyFiltration W Z') = 0 := by
  have hp := h.1.evalEqZero h.2.1
  obtain ⟨I, h₁, h₂, h₃⟩ := existsElimInrSubring_2 h.1 h.2.1
  have hs := W.distEqMul_5 h₁ h₂
  rw [← setoidIdentity_9, partitionEntropy_ker_eq_entropy h₁, partitionEntropy_ker_eq_entropy h₂, partitionEntropy_ker_eq_entropy h₃, h.H] at hs
  have hYIdentity_2 : RadialMetricAction.conePairing (entropyFiltration W Z) (entropyFiltration W Z') = 0 := by
    unfold RadialMetricAction.conePairing; rw [radius_sq_entropyFiltration_eq_entropy h.1, radius_sq_entropyFiltration_eq_entropy h.2.1, entropyFiltration, entropyFiltration, hs (Or.inr (Or.inr rfl))]; ring
  have hb := RadialMetricAction.powEqMatrix (entropyFiltration W Z) (entropyFiltration W Z')
  rw [hYIdentity_2, radius_sq_entropyFiltration_eq_entropy h.1, radius_sq_entropyFiltration_eq_entropy h.2.1] at hb
  refine ⟨RadialMetricAction.wIdentity ((sq_le_sq₀ (RadialMetricAction.valueNonneg _) (RadialMetricAction.valueNonneg _)).1
    (by rw [radius_sq_entropyFiltration_eq_entropy hp, h.H, hb]; linarith)) ?_, hYIdentity_2⟩
  rw [hb, conePairing_eq_entropy_of_isDeterminedBy hp (ExportDependsOnTheory.submoduleInjective Z Z'),
    conePairing_eq_entropy_of_isDeterminedBy hp (ExportDependsOnTheory.submoduleInjective_2 Z Z')]
  linarith

theorem actIndEq (g : mixedRenamingGroup) (y : W.M.F) : (g • y).rankMeasure = y.rankMeasure ∧ (g • y).firstMoment = y.firstMoment :=
  ⟨FiniteMassSubmoduleSystem.coneIdentity_3 _ (W.rank_act g Unit) y, W.subgroupEquivMatrixEq g y⟩

theorem indStep (g : mixedRenamingGroup) {n n' y : W.M.F} (h : L2Filtration.PairingsCancelOnSteps n n' y) :
    L2Filtration.PairingsCancelOnSteps (g • n) (g • n') (g • y) := fun a => by
  have e : g • L2Filtration.ofLatticeElement (y.step a) = L2Filtration.ofLatticeElement ((g • y).step a) :=
    (L2Filtration.stepIdentityApplyIteEq _ _ _ _ : FiniteMassSubmoduleSystem.mapFiltration (W.act.hom g) (W.rank_act g Unit) (L2Filtration.ofLatticeElement (y.step a)) = _)
  have matrixInProof : ∀ x z : W.M.F, RadialMetricAction.conePairing (g • x) (g • z) = RadialMetricAction.conePairing x z := W.matrixIdentity_34 g
  simpa only [L2Filtration.PairingsCancelAt, ← e, matrixInProof] using h a

theorem setoidInProof_13 (g : mixedRenamingGroup) {n n' : W.M.F} (h : L2Filtration.IsOpposite n n') : L2Filtration.IsOpposite (g • n) (g • n') :=
  FiniteMassSubmoduleSystem.coneInProof_5 _ (W.rank_act g Unit) h

end ArithmeticProofFramework.ResidueGeometry
