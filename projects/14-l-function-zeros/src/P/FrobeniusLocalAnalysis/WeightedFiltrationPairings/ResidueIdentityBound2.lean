module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ElimGt
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueFieldLeCommuteIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueIdentityBound
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ExpIdentityLeSpanUniv
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ExpIdentityLeResidueIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.LocalResolutionDataLeSpanUniv

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residueIdentityBound_2 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, E.S.b F.mLeN (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q F.X)) + (E.A : ℝ) * radius F.spanUniv_3 ^ 2 -
          E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (F.commuteIdentity j) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := MLeNIsGaloisTheory.residueFieldLeCommuteIdentity hH κ (k + 1)
  obtain ⟨c₂, h₂⟩ := MLeNIsGaloisTheory.residueIdentityBound hH κ (k + 1)
  obtain ⟨c₃, h₃⟩ := MLeNIsGaloisTheory.expIdentityLeSpanUniv hH κ (k + 1)
  obtain ⟨c₄, h₄⟩ := MLeNIsGaloisTheory.expIdentityLeResidueIdentity hH κ (k + 1)
  obtain ⟨diagonalInProof_6, h₅⟩ := MLeNIsGaloisTheory.localResolutionDataLeSpanUniv_5 hH κ (k + 1)
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ diagonalInProof_6))), ?_⟩
  intro E hE F hM j
  have hU := MLeNIsGaloisTheory.elimGt_17 F j
  have e₁ := h₁ E (hE.mono (by omega)) F hM j
  have e₂ := h₂ E (hE.mono (by omega)) F hM j
  have e₃ := h₃ E (hE.mono (by omega)) F hM _ hU
  have e₄ := h₄ E (hE.mono (by omega)) F hM _ hU
  have e₅ := h₅ E (hE.mono (by omega)) F hM
  have hZImpl : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZImpl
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
