module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentityBound2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataSubmodule_2 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : MeasurableBddAboveCarrier L) (b : ι → MeasurableBddAboveCarrier L)
      (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
      (H H' : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.MatrixPosCardBitsData m s₀ (E.P ^ e) → E.MatrixPosCardBitsData m s₀ (E.P ^ e * E.Υ ^ 2) → E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.MatrixPosCardBitsData m (b z) (E.P ^ e)) →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₀ → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (b z)) →
      E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 4) →
      IsUniformLocal (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity X Y) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.coeffIdentity X Y)) ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T))
          (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity X Y) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, h₀⟩ := MeasurableSetNNRealTheory.powBoundInProof_97 (L := L) k
  obtain ⟨c₁, h₁⟩ := MeasurableSetNNRealTheory.expIdentityBound_9 (L := L)
  refine ⟨0, max (max c₀ c₁) 1, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H H' T hι hr hreImpl hs rEqZero hValueEqZero_26 hf1 hHf1Identity hfb hR0Impl hR1 hRb hS hS' hU
  have hVU := MeasurableSetNNRealTheory.coeffIdentityGt_3 E r e hreImpl X Y H H' T hU
  have hW := MeasurableSetNNRealTheory.powGt_56 E r e hreImpl X Y H H' T hU
  have redInProof_15 := h₁ E (hE.mono (by omega)) e (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4))
    (E.coeffIdentity X Y) hW
  have hc : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have hsh := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_2 E.ℛ (a := s₀) (a' := s₁) hc
    ⟨rEqZero.1, rEqZero.2.1, E.g, E.logBound, E.hMulLeB, rEqZero.2.2.2.1⟩ ⟨hf1.1, hf1.2.1, E.g, E.logBound, E.hMulLeB, hf1.2.2.2.1⟩
    hs hHf1Identity.2.2.2.2 hf1.2.2.2.2 hHf1Identity.2.2.2.2 hVU hW (-1) (Or.inr rfl) redInProof_15
  have he := h₀ E (hE.mono (by omega))
  refine (ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 E.S _ _).trans ?_
  refine (distBound _ _ _ _).trans ?_
  rw [dist_self, add_zero, boxMidIdentityEq (E.ℛ.fractionRingAlgebraMap s₁ _ _), boxMidIdentityEq (E.ℛ.fractionRingAlgebraMap s₁ _ _), dist_comm]
  exact hsh.trans he

end ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory

end
