module
public import P.GaloisPrimeEstimates.WitnessContexts.NeZeroLeRflOfApplyCtxData
public import P.GaloisPrimeEstimates.WitnessPrimePowers.ExistsScIdentitySc
public import P.GaloisPrimeEstimates.WitnessPrimePowers.ExistsNeZeroOfApply
public import P.GaloisPrimeEstimates.WitnessPrimePowers.ExistsNeZeroLeRfl
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsNeZeroLeRfl (hH : NeZeroMeasurableConditionCondition L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ partInProof_3 : ℕ, c₂ ≤ partInProof_3 ∧ ∀ cF : ℕ, partInProof_3 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
    Nonempty (NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps) := by
  obtain ⟨algebraMapInProof, hAlgebraMapLeT, hL⟩ := existsNeZeroOfApply_2 hH c₂ hc₂
  obtain ⟨mvPolynomialBound, hcCImpl, hC⟩ := existsNeZeroLeRfl_8 hH c₂ hc₂
  refine ⟨max algebraMapInProof mvPolynomialBound, le_trans hAlgebraMapLeT (le_max_left _ _), ?_⟩
  intro cF hcF
  obtain ⟨cS, hS⟩ := existsScIdentitySc (L := L) c₂ cF (by omega)
  obtain ⟨c₁, hL'⟩ := hL cF (le_trans (le_max_left _ _) hcF)
  obtain ⟨c₃, hC'⟩ := hC cF (le_trans (le_max_right _ _) hcF)
  refine ⟨max cS (max c₁ c₃), ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp
  have hcSImpl : cS ≤ c := le_trans (le_max_left _ _) hc
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨sc₂, hI⟩ := hS w sc g (PairMemDomUpperData.RpowNonnegCondition.mono w hcSImpl hyp.logBound) hyp.eta
  obtain ⟨lv⟩ := hL' c hc₁ w sc g σ κ iA tA S q J Θ X V Ps s hyp sc₂ hI
  have hK := hC' c hc₃ w sc g σ κ iA tA S q J Θ X V Ps s hyp sc₂ hI
  choose K hK using hK
  exact ⟨⟨sc₂, hI, lv, K, fun p hp ↦ (hK p hp).1, fun p hp ↦ (hK p hp).2.1, fun p hp ↦ (hK p hp).2.2⟩⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
