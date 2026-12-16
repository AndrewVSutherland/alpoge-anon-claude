module

public import P.GaloisReductionEstimates.LocalResidueTowers.LocalResolutionDataBound
public import P.GaloisReductionEstimates.LocalResidueTowers.LocalResolutionDataLeUnivErase3
public import P.GaloisReductionEstimates.LocalResidueTowers.LocalResolutionDataLePow2
public import P.GaloisReductionEstimates.LocalResidueTowers.LocalResolutionDataLeUnivErase
public import P.GaloisReductionEstimates.LocalResidueTowers.LocalResolutionDataLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artinLSeriesLocalResolutionData_13 {E : LocalResolutionData L} {m r : ℕ} {δ δ' : ℝ} {a : MeasurableBddAboveCarrier L} (h : E.NeZeroSubmoduleCondition m r δ a) (hδ : δ ≤ δ') :
    E.NeZeroSubmoduleCondition m r δ' a := by
  intro q q' _ _ X X' h1 h2 h3 h4 h5
  exact (h q q' X X' h1 h2 h3 h4 h5).trans hδ

theorem localResolutionDataLeIco (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b F.B (E.S.isUnitIffEval F.univErase_2) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.EffectiveFormInjectiveCondition (E.S.isUnitIffEval (E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2)) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := IsGaloisLtOfLtOfLeTheory.localResolutionDataBound_2 hH (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := IsGaloisLtOfLtOfLeTheory.localResolutionDataLeUnivErase_2 hH (k + 1)
  obtain ⟨k₃, c₃, h₃⟩ := IsGaloisLtOfLtOfLeTheory.localResolutionDataLePow hH (k + 1)
  obtain ⟨k₄, c₄, h₄⟩ := IsGaloisLtOfLtOfLeTheory.localResolutionDataLeUnivErase hH (k + 1)
  obtain ⟨hCBound_3, diagonalInProof_6, h₅⟩ := IsGaloisLtOfLtOfLeTheory.localResolutionDataLePow_2 hH (k + 1)
  refine ⟨max k₁ (max k₂ (max k₃ (max k₄ hCBound_3))), max c₁ (max c₂ (max c₃ (max c₄ diagonalInProof_6))), ?_⟩
  intro E hE F hR
  have hZImpl : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZImpl
  have hInsertNotMem : ∀ j, j ≤ max k₁ (max k₂ (max k₃ (max k₄ hCBound_3))) → E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ j)⁻¹ (E.coneAckMembershipNe F.v) :=
    fun j hj => artinLSeriesLocalResolutionData_13 hR (inv_anti₀ (pow_pos hZ0 _) (pow_le_pow_right₀ hZImpl hj))
  have e₁ := h₁ E (hE.mono (by omega)) F (hInsertNotMem k₁ (by omega))
  have e₂ := h₂ E (hE.mono (by omega)) F (hInsertNotMem k₂ (by omega))
  have e₃ := h₃ E (hE.mono (by omega)) F (hInsertNotMem k₃ (by omega))
  have e₄ := h₄ E (hE.mono (by omega)) F (hInsertNotMem k₄ (by omega))
  have e₅ := h₅ E (hE.mono (by omega)) F (hInsertNotMem hCBound_3 (by omega))
  have hkeyImpl : 5 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hPowEqPowAdd : (0 : ℝ) < E.Z ^ k := pow_pos hZ0 k
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 5, mul_assoc]
    have h5 : 5 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hZ0]
      linarith [E.hZBound]
    calc (E.Z ^ k)⁻¹ * (5 * E.Z⁻¹) ≤ (E.Z ^ k)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr hPowEqPowAdd.le)
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have hβ : E.g.β * (5 * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_left hkeyImpl E.g.hValuePos.le
  linarith

end ArtinLSeries.LocalResolutionData

end
