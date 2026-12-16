module
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringAlgebraic6
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringAlgebraic7
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringAlgebraic3
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringAlgebraic4
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringAlgebraic
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringAlgebraic5

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsValuationSubringAlgebraic_3 (hH : NeZeroMeasurableConditionCondition L) :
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
      L2Filtration.PairingsCancelOnSteps (BallEvalCondition.top (w.A.res p.1.P)) (BallEvalCondition.existsCharZeroIsAlgClosed (w.A.res p.1.P)) (w.resInProof p (Λ.mvPolynomialEqAeval X)) ∧
        conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X)) (BallEvalCondition.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (w.resInProof p (Λ.mvPolynomialEqAeval X) ⊞₂ BallEvalCondition.top (w.A.res p.1.P))) (w.resInProof p (Λ.mvPolynomialEqAeval X) ⊞₂ BallEvalCondition.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        k • w.resInProof p (Λ.mvPolynomialEqAeval X) = w.resInProof p (Λ.mvPolynomialEqAeval (submoduleExpIdentity w X pos W)) ∧
        L2Filtration.PairingsCancelOnSteps (TrdegSubmoduleCondition.top (w.A.res p.1.P)) (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed (w.A.res p.1.P)) (w.resInProof p (Λ.mvPolynomialEqAeval X)) ∧
        ∀ C, ExpIdentitySpanCondition w p W C → 0 ≤ conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X)) C := by
  obtain ⟨c1, h1⟩ := ResNeZeroTheory.existsValuationSubringAlgebraic_7 hH
  obtain ⟨c2, h2⟩ := ResNeZeroTheory.existsValuationSubringAlgebraic_6 hH
  obtain ⟨c3Impl, h3⟩ := ResNeZeroTheory.existsValuationSubringAlgebraic_13 hH
  obtain ⟨ofNatCond, h4⟩ := ResNeZeroTheory.existsValuationSubringAlgebraic_12 hH
  obtain ⟨ofNatCond_2, h5⟩ := ResNeZeroTheory.existsValuationSubringAlgebraic_9 hH
  obtain ⟨dvdRflAlg, h6Impl⟩ := ResNeZeroTheory.existsValuationSubringAlgebraic_8 hH
  refine ⟨c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + dvdRflAlg, ?_⟩
  intro c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ X pos ω _ W hG k TrdegSubmoduleCondition BallEvalCondition realInProof_48 hAddIdentity_12 hBX hBMemW hGt_11 hRangeGt
  exact ⟨h1 c (by omega) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X pos ω W hG k TrdegSubmoduleCondition BallEvalCondition realInProof_48 hAddIdentity_12 hBX hBMemW hGt_11 hRangeGt, h2 c (by omega) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X pos ω W hG k TrdegSubmoduleCondition BallEvalCondition realInProof_48 hAddIdentity_12 hBX hBMemW hGt_11 hRangeGt, h3 c (by omega) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X pos ω W hG k TrdegSubmoduleCondition BallEvalCondition realInProof_48 hAddIdentity_12 hBX hBMemW hGt_11 hRangeGt, h4 c (by omega) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X pos ω W hG k TrdegSubmoduleCondition BallEvalCondition realInProof_48 hAddIdentity_12 hBX hBMemW hGt_11 hRangeGt, h5 c (by omega) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X pos ω W hG k TrdegSubmoduleCondition BallEvalCondition realInProof_48 hAddIdentity_12 hBX hBMemW hGt_11 hRangeGt, h6Impl c (by omega) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X pos ω W hG k TrdegSubmoduleCondition BallEvalCondition realInProof_48 hAddIdentity_12 hBX hBMemW hGt_11 hRangeGt⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition
