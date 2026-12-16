module
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.LocalResolutionDataNeZero2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisNeZeroTheory_3

theorem localResolutionDataNeZero_9 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → MeasurableBddAboveCarrier L) (s : MeasurableBddAboveCarrier L) (mvPolynomialGt_2 hQuotOfSizeIdentity naturalInProof_52 : ι → ℕ)
      [∀ i, NeZero (mvPolynomialGt_2 i)] [∀ i, NeZero (hQuotOfSizeIdentity i)] [∀ i, NeZero (naturalInProof_52 i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (mvPolynomialGt_2 i))
      (W : ∀ i, MixedSampleSpace → expIdentity E.w.D (hQuotOfSizeIdentity i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.MatrixPosCardBitsData m (a i) (mvPolynomialGt_2 i)) →
      (∀ i, E.MatrixPosCardBitsData m (c i) (hQuotOfSizeIdentity i)) → (∀ i, E.MatrixPosCardBitsData m s (naturalInProof_52 i)) → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (c i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (naturalInProof_52 i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (hQuotOfSizeIdentity i)) →
      E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition W → E.LocalResolutionDataCondition D → IsUniformLocal (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      ArithmeticProofFramework.ResidueGeometry.Indep (fun ω => ((fun i => X i ω), (fun i => W i ω))) (fun ω i => D i ω) →
      conePairing (E.S.polynomialIdentity (E.spanUniv a mvPolynomialGt_2 X)) (E.S.polynomialIdentity (E.spanUniv c hQuotOfSizeIdentity W)) ≤
        conePairing (E.S.polynomialIdentity (E.spanUniv a mvPolynomialGt_2 X ⊞₂ E.spanUniv (fun _ => s) naturalInProof_52 D)) (E.S.polynomialIdentity (E.spanUniv c hQuotOfSizeIdentity W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₀, h⟩ := SurjectiveEvalDistCommTheory.localResolutionDataNeZero_6 (L := L) κ k
  refine ⟨k', c₀, ?_⟩
  intro E hE ι _ _ m r a c s mvPolynomialGt_2 hQuotOfSizeIdentity naturalInProof_52 _ _ _ X W D hcard hr hFa hFc hFs hRs _ numInProof_5 _ hX hW hD hXD _
  exact h E hE m r a c s mvPolynomialGt_2 hQuotOfSizeIdentity naturalInProof_52 X W D hcard hr hFa hFc hFs hRs numInProof_5 hX hW hD hXD

end IsGaloisNeZeroTheory_3

end ArtinLSeries.LocalResolutionData

end
