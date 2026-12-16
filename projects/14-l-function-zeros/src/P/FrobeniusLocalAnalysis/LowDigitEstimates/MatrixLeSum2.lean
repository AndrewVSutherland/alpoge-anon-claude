module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.FinsuppIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MulLeTop2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MulLeTop
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MulLeTop3
public import P.GaloisReductionEstimates.UniformModularVariables.MulLeTop

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MulInvIsGaloisTheory

theorem matrixLeSum_4 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → MeasurableBddAboveCarrier L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.MatrixPosCardBitsData m (b i) (q i)) → (∀ i, E.MatrixPosCardBitsData m (c i) (q i)) → (∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → E.LocalResolutionDataCondition X →
      conePairing (E.S.polynomialIdentity (E.spanUniv b q X)) (E.S.polynomialIdentity (E.spanUniv c q X)) ≤ ∑ i, rangeIoi_6 m (c i) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := InvEqOneDivFixTheory.mulLeTop_3 (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := InvEqOneDivFixTheory.mulLeTop_5 (L := L) κ (k + 1)
  obtain ⟨c₃, h₃⟩ := InvEqOneDivFixTheory.mulLeTop_6 (L := L) κ (k + 1)
  obtain ⟨c₄, h₄⟩ := InvEqOneDivFixTheory.mulLeTop_4 (L := L) κ (k + 1)
  refine ⟨k₂, max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r b c q _ X hι hr hb hc flagInProof hCardBound_12 htop hJImpl
  obtain ⟨D, H, hU⟩ := InvEqOneDivFixTheory.finsuppIdentity E r q X hJImpl
  have e₁ := h₁ E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m r b c q X D H hι hr hb hc hCardBound_12
    htop hU
  have e₂ := h₂ E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m r b c q X D H hι hr hb hc flagInProof
    hCardBound_12 htop hU
  have e₃ := h₃ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r b c q X D H hι hr hb hc hCardBound_12
    htop hU
  have e₄ := h₄ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m r b c q X D H hι hr hb hc hCardBound_12
    htop hU
  have hZ1 : (0 : ℝ) < E.Z := by linarith [E.hZBound]
  have hPowEqPowAdd : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos hZ1 k)
  have hAlgebraicIndependentGt : E.Z⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.hZBound])
  have hZImpl : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    nlinarith
  linarith

end MulInvIsGaloisTheory

end ArtinLSeries.LocalResolutionData

end
