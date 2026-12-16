module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LocalResolutionDataBound
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.InlBoundEqStep
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LocalResolutionDataLeSpanUniv2
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ExpBound
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.SumMemSubmodule
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LocalResolutionDataLeSpanUniv

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem REqIsGaloisTheory_2.artinLSeriesLocalResolutionData_13 {E : LocalResolutionData L} {m r : ℕ} {δ δ' : ℝ} {a : MeasurableBddAboveCarrier L} (h : E.NeZeroSubmoduleCondition m r δ a)
    (hδ : δ ≤ δ') : E.NeZeroSubmoduleCondition m r δ' a := by
  intro q q' _ _ X X' hq hq' hX hX' hpr
  exact le_trans (h q q' X X' hq hq' hX hX' hpr) hδ

theorem localResolutionDataBound (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b F.B (E.S.isUnitIffEval F.u) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.isUnitIffEval F.spanUniv_14) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := REqIsGaloisTheory_2.localResolutionDataBound_5 hH (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := REqIsGaloisTheory_2.inlBoundEqStep_2 hH (k + 1)
  obtain ⟨k₃, c₃, h₃⟩ := REqIsGaloisTheory_2.localResolutionDataLeSpanUniv hH (k + 1)
  obtain ⟨k₄, c₄, h₄⟩ := REqIsGaloisTheory_2.expBound_42 hH (k + 1)
  obtain ⟨hCBound_3, diagonalInProof_6, h₅⟩ := REqIsGaloisTheory_2.localResolutionDataBound_4 hH (k + 1)
  obtain ⟨hJumpEqJumpLift, c₆, h₆⟩ := REqIsGaloisTheory_2.localResolutionDataLeSpanUniv_3 hH (k + 1)
  refine ⟨k₁ + k₂ + k₃ + k₄ + hCBound_3 + hJumpEqJumpLift, c₁ + c₂ + c₃ + c₄ + diagonalInProof_6 + c₆, ?_⟩
  intro E hE F hR
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hInsertNotMem : ∀ k₀ : ℕ, k₀ ≤ k₁ + k₂ + k₃ + k₄ + hCBound_3 + hJumpEqJumpLift → E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k₀)⁻¹ (E.coneAckMembershipNe F.v) := by
    intro k₀ hk₀
    refine REqIsGaloisTheory_2.artinLSeriesLocalResolutionData_13 hR ?_
    exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ (by linarith) hk₀)
  have s₁ := h₁ E (hE.mono (by omega)) F (hInsertNotMem k₁ (by omega))
  have s₂ := h₂ E (hE.mono (by omega)) F (hInsertNotMem k₂ (by omega))
  have s₃ := h₃ E (hE.mono (by omega)) F (hInsertNotMem k₃ (by omega))
  have s₄ := h₄ E (hE.mono (by omega)) F (hInsertNotMem k₄ (by omega))
  have s₅ := h₅ E (hE.mono (by omega)) F (hInsertNotMem hCBound_3 (by omega))
  have s₆ := h₆ E (hE.mono (by omega)) F (hInsertNotMem hJumpEqJumpLift (by omega))
  have hb : 0 < E.g.β := E.g.hValuePos
  have hi : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos (by linarith) k)
  have hAlgebraicIndependentGt : E.Z⁻¹ * 6 ≤ 1 := by
    calc E.Z⁻¹ * 6 = 6 / E.Z := by ring
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hErrBound : E.g.β * (E.Z ^ (k + 1))⁻¹ * 6 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc E.g.β * (E.Z ^ (k + 1))⁻¹ * 6 = (E.g.β * (E.Z ^ k)⁻¹) * (E.Z⁻¹ * 6) := by
          rw [pow_succ, mul_inv]; ring
      _ ≤ (E.g.β * (E.Z ^ k)⁻¹) * 1 := mul_le_mul_of_nonneg_left hAlgebraicIndependentGt (mul_pos hb hi).le
      _ = E.g.β * (E.Z ^ k)⁻¹ := mul_one _
  linarith

end ArtinLSeries.LocalResolutionData

end
