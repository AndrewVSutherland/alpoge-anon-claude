module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SpanUnivEqZero
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.LocalResolutionDataLeSpanUniv2
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.MatrixIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataLeSpanUniv_5 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
      (E.A : ℝ) * radius F.spanUniv_3 ^ 2 - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.spanUniv_3 (E.mLeN_2 (spanUniv_13 F)) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := MLeNRLeTheory.spanUnivEqZero_3 (L := L)
  obtain ⟨c₂, h₂⟩ := MLeNRLeTheory.localResolutionDataLeSpanUniv_2 hH κ k
  refine ⟨max c₁ c₂, fun E hE F hM => ?_⟩
  have hm := h₁ E (hE.mono (le_max_left _ _)) F
  have hi := h₂ E (hE.mono (le_max_right _ _)) F hM
  have key := (E.S.surjectiveIffValuation.matrixEqDist F.spanUniv_3 (E.A • spanUniv_13 F)).1
  rw [REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory.ExtIsGaloisTheory.matrixIdentity_278 E.w.toExt hm, matrixIdentity_2] at key
  exact hi.trans key

end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory

end
