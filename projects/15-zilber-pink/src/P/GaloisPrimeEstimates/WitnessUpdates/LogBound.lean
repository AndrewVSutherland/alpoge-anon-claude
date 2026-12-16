module
public import P.GaloisPrimeEstimates.WitnessUpdates.LoUpdate
public import P.GaloisPrimeEstimates.WitnessUpdates.SubEqSubmoduleSystem
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqLoLeTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem logBound_42 (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) :
    sc.T ^ c ≤ (K.Γ : ℝ) ∧ 1 ≤ quantitativeInProof_2 p ∧ quantitativeInProof_2 p ≤ realInProof ∧ 2 * quantitativeInProof_2 p ≤ (quantitativeInProof p : ℝ) ^ logIdealRingHom p := by
  have hAddLeFoldl := K.logBound
  have isPreconnectedInProof_12 : sc.T ^ c ≤ g.β := hAddLeFoldl.1.2.2.2.1
  have hRealBound_5 : (1 : ℝ) ≤ realInProof := by linarith [K.hRealBound]
  have hT : (1 : ℝ) ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ hRealBound_5
  have hβ : (1 : ℝ) ≤ g.β := (one_le_pow₀ hT).trans isPreconnectedInProof_12
  have logInProof_149 : (1 : ℝ) ≤ g.β * realInProof := one_le_mul_of_one_le_of_one_le hβ hRealBound_5
  have h1 : g.β ≤ g.β * realInProof := le_mul_of_one_le_right (by linarith) hRealBound_5
  have h2 : g.β * realInProof ≤ (g.β * realInProof) ^ 3 := le_self_pow₀ logInProof_149 (by norm_num)
  have hP2 : (2 : ℝ) ≤ (quantitativeInProof p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ (quantitativeInProof p : ℝ) := by linarith
  obtain ⟨-, hf1, hfd⟩ := idealEqLogIdeal p
  have hHf1Identity : 1 ≤ logIdealRingHom p := hf1
  have hFiniteDimensionalIdentity_4 : logIdealRingHom p ≤ Fintype.card w.D := by rw [PairMemDomUpperData.cardEqFinrank]; exact hfd
  have hQf : quantitativeInProof_2 p ≤ (quantitativeInProof p : ℝ) ^ logIdealRingHom p := pow_le_pow_right₀ hP1 (Nat.sub_le _ _)
  have hfDImpl : (quantitativeInProof p : ℝ) ^ logIdealRingHom p ≤ (quantitativeInProof p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 hFiniteDimensionalIdentity_4
  refine ⟨isPreconnectedInProof_12.trans (h1.trans (h2.trans K.hRealBound_2)), one_le_pow₀ hP1, hQf.trans (hfDImpl.trans K.primrecSuccNonneg), ?_⟩
  have hsplit : (quantitativeInProof p : ℝ) ^ logIdealRingHom p = quantitativeInProof_2 p * (quantitativeInProof p : ℝ) := by
    unfold quantitativeInProof_2
    rw [← pow_succ, Nat.sub_add_cancel hHf1Identity]
  rw [hsplit, mul_comm]
  have hAevalGtElim : (0 : ℝ) ≤ quantitativeInProof_2 p := by linarith [one_le_pow₀ (n := logIdealRingHom p - 1) hP1, show quantitativeInProof_2 p = (quantitativeInProof p : ℝ) ^ (logIdealRingHom p - 1) from rfl]
  exact mul_le_mul_of_nonneg_left hP2 hAevalGtElim

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqLoLeTheory
