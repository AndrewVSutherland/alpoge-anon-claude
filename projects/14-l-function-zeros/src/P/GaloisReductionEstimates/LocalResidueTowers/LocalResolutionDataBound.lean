module

public import P.GaloisReductionEstimates.LocalResidueTowers.TopLeToNNReal
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PowLeSqrt
public import P.GaloisReductionEstimates.LocalResidueTowers.DistIdentity
public import P.GaloisReductionEstimates.LocalResidueTowers.MatrixLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataBound_2 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b F.B (E.S.isUnitIffEval F.univErase_2) + E.S.b (entropyFiltration E.w.W F.X.V) (E.S.isUnitIffEval F.univErase_2) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (F.B ⊞₂ entropyFiltration E.w.W F.X.V) (E.S.isUnitIffEval F.univErase_2) := by
  intro k
  obtain ⟨flipCondition, cs, hs⟩ := ArtinLSeries.LocalResolutionData.distLePow_26 (L := L) 6 k
  obtain ⟨valueEqZero_48, co, ho⟩ := EvalAddMonoidHomProdMapTheory.matrixLePow_28 (L := L) (flipCondition + 1)
  obtain ⟨cn, hn⟩ := EvalAddMonoidHomProdMapTheory.distIdentity_78 (L := L)
  refine ⟨valueEqZero_48, max (max cs co) (max cn (flipCondition + 4)), fun E hE F hR => ?_⟩
  have submoduleSpanInProof_53 : E.SubringLamCondition cs := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hPowIdentity_19 : E.SubringLamCondition co := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hAddBound_21 : E.SubringLamCondition cn := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc : flipCondition + 4 ≤ max (max cs co) (max cn (flipCondition + 4)) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hMatrixBound_2, hNatDegreeLeN_3, hMonotoneEqMono, hVn, hd, hip⟩ := hn E hAddBound_21 F
  have aMemB := ho E hPowIdentity_19 F hR
  have hZImpl := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hZ1 : 1 ≤ E.Z := by linarith
  have hcR : flipCondition + 4 ≤ E.matrixInProof_11 := hc.trans hE.1
  have hZT : E.Z ^ (flipCondition + 4) ≤ E.sc.T := (pow_le_pow_right₀ hZ1 hc).trans hE.2.1
  have coefficientNormInProof : 1 ≤ E.sc.T := (one_le_pow₀ hZ1).trans hZT
  have hT0Impl : 0 < E.sc.T := by linarith
  have hPowBound_72 : E.sc.T ^ E.matrixInProof_11 ≤ E.g.β := E.logBound.1.2.2.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
  have filterInProof_54 : 0 < E.g.β := lt_of_lt_of_le (pow_pos hT0Impl _) hPowBound_72
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (flipCondition + 1))⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (pow_nonneg hT0Impl.le 2)
      _ ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hT0Impl 3) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
            (pow_nonneg hT0Impl.le 2)
      _ = E.sc.T⁻¹ := by field_simp; try ring
      _ ≤ (E.Z ^ (flipCondition + 4))⁻¹ := inv_anti₀ (pow_pos hZ0 _) hZT
      _ ≤ (E.Z ^ (flipCondition + 1))⁻¹ := inv_anti₀ (pow_pos hZ0 _) (pow_le_pow_right₀ hZ1 (by omega))
  have hε : conePairing (E.S.polynomialIdentity F.B) (E.S.polynomialIdentity (entropyFiltration E.w.W F.X.V)) - conePairing F.B (entropyFiltration E.w.W F.X.V) ≤ (E.Z ^ flipCondition)⁻¹ := by
    have h2 : 2 * (E.Z ^ (flipCondition + 1))⁻¹ ≤ (E.Z ^ flipCondition)⁻¹ := by
      rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
      have : 2 * E.Z⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hZ0]; linarith
      calc (E.Z ^ flipCondition)⁻¹ * (2 * E.Z⁻¹) ≤ (E.Z ^ flipCondition)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.2 (pow_nonneg hZ0.le _))
        _ = (E.Z ^ flipCondition)⁻¹ := mul_one _
    linarith
  have hvol : E.S.integralIdentity (E.S.isUnitIffEval F.univErase_2) = 0 := (E.S.surjectiveIffValuation.integralIdentityIdentity F.univErase_2 F.univErase_2).2.1
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg filterInProof_54.le hZ0.le)
  have hdist : dist (E.S.isUnitIffEval F.univErase_2) L2Point.o ≤ E.A * E.Z ^ 6 := by
    rw [hA]
    calc dist (E.S.isUnitIffEval F.univErase_2) L2Point.o ≤ E.g.β * E.Z ^ 6 := hd
      _ ≤ E.g.β * E.Z * E.Z ^ 6 := by
          have : E.g.β * E.Z ^ 6 ≤ E.g.β * E.Z ^ 6 * E.Z :=
            le_mul_of_one_le_right (mul_nonneg filterInProof_54.le (pow_nonneg hZ0.le _)) hZ1
          linarith [show E.g.β * E.Z ^ 6 * E.Z = E.g.β * E.Z * E.Z ^ 6 by ring]
  have integerInProof_24 : radius F.B ≤ E.Z ^ 6 := hNatDegreeLeN_3.trans (le_self_pow₀ hZ1 (by norm_num))
  have hPowEqMono_8 : radius (entropyFiltration E.w.W F.X.V) ≤ E.Z ^ 6 :=
    hVn.trans (pow_le_pow_right₀ hZ1 (by norm_num))
  exact hs E submoduleSpanInProof_53 F.B (entropyFiltration E.w.W F.X.V) (E.S.isUnitIffEval F.univErase_2) hMatrixBound_2 hMonotoneEqMono integerInProof_24 hPowEqMono_8 hε hvol hdist

end ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory

end
