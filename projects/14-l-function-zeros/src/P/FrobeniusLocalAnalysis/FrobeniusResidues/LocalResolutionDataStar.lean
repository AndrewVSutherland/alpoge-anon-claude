module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataSubmodule3
public import P.GaloisReductionEstimates.UniformModularVariables.LocalResolutionDataSubmodule

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem star : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : MeasurableBddAboveCarrier L) (b : ι → MeasurableBddAboveCarrier L)
      (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
      (H : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.MatrixPosCardBitsData m s₀ (E.P ^ e) → E.MatrixPosCardBitsData m s₀ (E.P ^ e * E.Υ ^ 2) → E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.MatrixPosCardBitsData m (b z) (E.P ^ e)) →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₀ → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (b z)) →
      E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 4) →
      IsUniformLocal (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      let β := E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂
        E.spanUniv b (fun _ => E.P ^ e) T
      dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity X Y) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ Y ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T))
          (E.S.polynomialIdentity β) ≤ (E.Z ^ k)⁻¹ ∧
        |conePairing (E.S.repEqZero X) (E.S.polynomialIdentity β) - rangeIoi_6 m s₀| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := InvAntiMulInvTheory.localResolutionDataSubmodule (L := L) κ k
  obtain ⟨k₂, c₂, h₂⟩ := InvAntiMulInvTheory.localResolutionDataSubmodule_5 (L := L) κ k
  refine ⟨max k₁ k₂, max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T hι hr hreImpl hs f₁ f₂ f₃ f₄ fb r₀ r₁ normLeC maxInProof_119 maxInProof_124 hU
  have hZImpl : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hδ : ∀ k₀, k₀ ≤ max k₁ k₂ → (E.Z ^ max k₁ k₂)⁻¹ ≤ (E.Z ^ k₀)⁻¹ := fun k₀ hk =>
    inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hZImpl) _) (pow_le_pow_right₀ hZImpl hk)
  have hR : ∀ (a : MeasurableBddAboveCarrier L) (k₀ : ℕ), k₀ ≤ max k₁ k₂ → E.NeZeroSubmoduleCondition m r (E.Z ^ max k₁ k₂)⁻¹ a →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k₀)⁻¹ a := fun a k₀ hk h => NeZeroSubmoduleCondition.mono le_rfl le_rfl (hδ k₀ hk) h
  have hk₁ : k₁ ≤ max k₁ k₂ := le_max_left _ _
  have hk₂ : k₂ ≤ max k₁ k₂ := le_max_right _ _
  exact ⟨h₁ E (hE.mono (le_max_left _ _)) m r e s₀ s₁ b X Y H T hι hr hreImpl hs f₁ f₂ f₃ f₄ fb
      (hR _ _ hk₁ r₀) (hR _ _ hk₁ r₁) (fun z => hR _ _ hk₁ (normLeC z)) maxInProof_119 maxInProof_124 hU,
    h₂ E (hE.mono (le_max_right _ _)) m r e s₀ s₁ b X Y H T hι hr hreImpl hs f₁ f₂ f₃ f₄ fb
      (hR _ _ hk₂ r₀) (hR _ _ hk₂ r₁) (fun z => hR _ _ hk₂ (normLeC z)) maxInProof_119 maxInProof_124 hU⟩

end ArtinLSeries.LocalResolutionData

end
