module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.Shift
public import P.EntropyEstimates.ScaleWindowEstimates.Small
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem neZeroLeLog_10 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
      FamilyOperations.submoduleInProof_46 (FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  obtain ⟨CsImpl, cs, hs⟩ := LeOfPowLePowLeftRpowLeRpowTheory.shift hH
  obtain ⟨subgroupEquiv_3, cm, hm⟩ := LeOfPowLePowLeftRpowLeRpowTheory.small hH
  refine ⟨CsImpl + subgroupEquiv_3, cs + cm, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 hinj qInProof hToRingEquivEqBy hLogLePow_15 Q _ hQ1Impl hQ2Impl J
  refine hm w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) 𝓔 hinj qInProof
    hToRingEquivEqBy hLogLePow_15 Q (fun i => powLeQ_2 sc (Nat.cast_nonneg _) (by omega) (hQ1Impl i)) hQ2Impl J ?_
  intro N₁ _ hN₁ X D hXD
  have hle := FamilyOperations.actUnivCard (hs w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega))
    𝓔 hinj qInProof hToRingEquivEqBy hLogLePow_15 Q (fun i => powLeQ_2 sc (Nat.cast_nonneg _) (by omega) (hQ1Impl i)) hQ2Impl J N₁ hN₁) 1
  have h2 := hle.2 X D hXD
  have hD : IsUniformLocal D := hXD.snd
  have hCutEqMin : (FamilyOperations.univCard 1 (FamilyOperations.distDistBound 1 id (FamilyOperations.aevalIff : FamImpl w (matrixInProof_2 κ m → ZMod N₁)))).Y D = 0 := by
    show aevalEqRange w.A.toGaussianGeometry 1 ((FamilyOperations.aevalIff : FamImpl w (matrixInProof_2 κ m → ZMod N₁)).Y D ⊞₂
      (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => id (D o)) = 0
    rw [one_smul]
    exact FamilyOperations.fixSubmoduleMatrixEq (FamilyOperations.aevalIff : FamImpl w (matrixInProof_2 κ m → ZMod N₁)) D hD
  rw [hCutEqMin, boxEqTop, boxEqTop] at h2
  exact h2

end ArtinLSeries.Filter
