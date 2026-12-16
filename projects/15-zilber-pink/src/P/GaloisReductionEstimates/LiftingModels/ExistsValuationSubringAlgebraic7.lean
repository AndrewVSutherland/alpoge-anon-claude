module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
import P.GaloisReductionEstimates.LiftingModels.Surjective
import P.GaloisReductionEstimates.RationalBoxSums.IInfCongrConeEq
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.GaloisReductionEstimates.LiftingModels.Height
import P.GaloisReductionEstimates.LiftingModels.ResTop
import P.GaloisReductionEstimates.LiftingModels.HuMove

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

theorem existsValuationSubringAlgebraic_6 (hH : NeZeroMeasurableConditionCondition L) :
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
      conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X)) (BallEvalCondition.top (w.A.res p.1.P)) = 0 := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ X pos ω _ W hG k TrdegSubmoduleCondition BallEvalCondition _ _ _ hBMemW hGt_11 _
  haveI : w.W.IsDense := Ext.isDense _
  have hind : Indep (fun o γ => X γ o) (fun o α => W α o) := IsDenseEqvTheory_2.indepInProof_6 hG.hGt
  have hfix : IsFixedByStabilizer (fun o γ => X γ o) (Λ.mvPolynomialEqAeval X) := by
    intro g' hg
    unfold PairMemDomUpperData.FamImpl.mvPolynomialEqAeval
    rw [spanIdentity_2]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) ((iffCardSubmoduleIndep.1 hG.hGt_2).1 γ)).mono (fun o o' h => congrFun h γ) g' hg
  have h0 : conePairing (Λ.mvPolynomialEqAeval X) (BallEvalCondition.top w.W) = 0 := by
    rw [hBMemW.top]
    exact (matrixIdentity_19 hind hfix).2
  have hk : L2Filtration.PairingsCancelOnSteps (BallEvalCondition.top w.W) (BallEvalCondition.existsCharZeroIsAlgClosed w.W) (Λ.mvPolynomialEqAeval X) := FamElimInrDepNilData.lamInProof_4 (IsFixedByStabilizer.existsMvPolynomialAeval hfix hGt_11)
  have hu : QuantitativeCondition w.toSubmoduleMaskElimMaskData (BallEvalCondition.top w.W) := by
    rw [hBMemW.top]
    exact setoidKer_2 hBMemW.detLog
  have hr : L2Filtration.IsOpposite (w.resInProof p (BallEvalCondition.top w.W)) (w.resInProof p (BallEvalCondition.existsCharZeroIsAlgClosed w.W)) := by
    simpa using resTop w.toSubmoduleMaskElimMaskData p BallEvalCondition 1
  have hred := (resEqMatrix w.toSubmoduleMaskElimMaskData p hu (renamingConditionSubmodule BallEvalCondition) (FamElimInrDepNilData.topInProof BallEvalCondition) (FamElimInrDepNilData.topInProof BallEvalCondition) hk hr).2.1
  rw [← resEqTop w.toSubmoduleMaskElimMaskData p BallEvalCondition, hred, h0]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResNeZeroTheory
