module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisReductionEstimates.LiftingModels.ResTop
public import P.GaloisReductionEstimates.LiftingModels.TopToExt
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.Framework.PointHyperplaneModels.ModelAxioms.HzBox
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResNeZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem spanInProof_9 {K : Type} [Field K] {W : GaussianGeometry K} {Ξ hyInProof_2 : W.M.F} (powerSeriesCoeff_13 : L2Filtration.IsOpposite Ξ hyInProof_2) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (u i)) : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (boxSum s u) := by
  apply L2Filtration.IsOpposite.comapBoundHA powerSeriesCoeff_13
  have h₁ := matrixBound_2 Ξ s u
  have h₂ := matrixBound_2 hyInProof_2 s u
  have h₀ : ∑ i ∈ s, (conePairing Ξ (u i) + conePairing hyInProof_2 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [matrixIdentity Ξ, matrixIdentity hyInProof_2]; exact L2Filtration.IsOpposite.evalIffAeval powerSeriesCoeff_13 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [matrixIdentity (boxSum s u) Ξ, matrixIdentity (boxSum s u) hyInProof_2]
  linarith

theorem existsValuationSubringAlgebraic_7 (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof)
      (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → MixedSampleSpace → expIdentity w.D ω),
      ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W →
    ∀ (k : mixedRenamingGroup) (TrdegSubmoduleCondition BallEvalCondition : FamElimInrDepNilData), (∀ γ, moveVar k (X γ) = submoduleExpIdentity w X pos W γ) → (∀ α, moveVar k (W α) = W α) →
      TrdegSubmoduleCondition.Is (fun o α => X (pos α) o) → BallEvalCondition.Is (fun o α => W α o) → BallEvalCondition.LocSetoidCondition (fun o γ => X γ o) →
      TrdegSubmoduleCondition.LocSetoidCondition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      L2Filtration.PairingsCancelOnSteps (BallEvalCondition.top (w.A.res p.1.P)) (BallEvalCondition.existsCharZeroIsAlgClosed (w.A.res p.1.P)) (w.resInProof p (Λ.mvPolynomialEqAeval X)) := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ X pos ω _ W hG k TrdegSubmoduleCondition BallEvalCondition _ _ _ hBMemW hGt_11 _
  haveI : w.W.IsDense := w.toSubmoduleMaskElimMaskData.isDense
  have ihInProof_2 : L2Filtration.IsOpposite (BallEvalCondition.top w.W) (BallEvalCondition.existsCharZeroIsAlgClosed w.W) := topInProof_6 w.toSubmoduleMaskElimMaskData BallEvalCondition
  have hXLeExp : ∀ γ, IsUniformLocal (X γ) := (iffCardSubmoduleIndep.mp hG.hGt_2).1
  have nonnegativeLeMax : ∀ γ ∈ (Finset.univ : Finset ν),
      L2Filtration.PairingsCancelOnSteps (BallEvalCondition.top w.W) (BallEvalCondition.existsCharZeroIsAlgClosed w.W) (Λ.part γ (X γ)) := by
    intro γ _
    have hfunImpl : IsDeterminedBy (X γ) (fun o γ' => X γ' o) := fun o o' h => congrFun h γ
    have hfix : IsFixedByStabilizer (fun o γ' => X γ' o) (Λ.part γ (X γ)) := IsFixedByStabilizer.mono (Λ.fix γ (X γ) (hXLeExp γ)) hfunImpl
    exact (topEqMatrix w.toSubmoduleMaskElimMaskData BallEvalCondition (Λ.topInProof_2 γ (X γ) (hXLeExp γ)) (IsFixedByStabilizer.existsMvPolynomialAeval hfix hGt_11)).1
  have hy : L2Filtration.PairingsCancelOnSteps (BallEvalCondition.top w.W) (BallEvalCondition.existsCharZeroIsAlgClosed w.W) (Λ.mvPolynomialEqAeval X) := spanInProof_9 ihInProof_2 Finset.univ nonnegativeLeMax
  have htop : BallEvalCondition.top w.W = entropyFiltration w.W (fun o α => W α o) := by
    have hB' : Setoid.ker (fun o α => W α o) = BallEvalCondition.existsArithmeticAbelianHeights := hBMemW
    unfold entropyFiltration FamElimInrDepNilData.top
    rw [hB']
  have hu : QuantitativeCondition w.toSubmoduleMaskElimMaskData (BallEvalCondition.top w.W) := by
    rw [htop]
    exact setoidKer_2 hBMemW.detLog
  have hu' : QuantitativeCondition w.toSubmoduleMaskElimMaskData (BallEvalCondition.existsCharZeroIsAlgClosed w.W) := renamingConditionSubmodule BallEvalCondition
  have hr : L2Filtration.IsOpposite (w.resInProof p (BallEvalCondition.top w.W)) (w.resInProof p (BallEvalCondition.existsCharZeroIsAlgClosed w.W)) := by
    simpa only [one_smul] using resTop w.toSubmoduleMaskElimMaskData p BallEvalCondition 1
  have hk := (resEqMatrix w.toSubmoduleMaskElimMaskData p hu hu' ihInProof_2 ihInProof_2 hy hr).1
  rwa [resEqTop w.toSubmoduleMaskElimMaskData p BallEvalCondition, resIdentity_13 w.toSubmoduleMaskElimMaskData p BallEvalCondition] at hk

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResNeZeroTheory
