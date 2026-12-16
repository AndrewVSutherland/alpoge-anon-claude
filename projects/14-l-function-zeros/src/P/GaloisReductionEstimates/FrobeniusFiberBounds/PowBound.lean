module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

theorem powBoundInProof_496 {realInProof β IntermediateFieldFiniteDimensional_2 nN instIsUltrametricDistMatrix : ℝ} (hT : 100 ≤ realInProof) (hβ : 1 ≤ β) (coeEvalRingHom : β ≤ IntermediateFieldFiniteDimensional_2) (inlInr : 0 ≤ nN)
    (hN : nN ≤ realInProof ^ 6) (hU0Impl : 0 ≤ instIsUltrametricDistMatrix) (hU : instIsUltrametricDistMatrix ≤ realInProof ^ 6) :
    realInProof ^ (-40 : ℤ) * (nN + instIsUltrametricDistMatrix) / 2 + 12 * (β * realInProof ^ (-140 : ℤ)) / ((realInProof ^ (-40 : ℤ)) ^ 2 * IntermediateFieldFiniteDimensional_2) +
      2 * realInProof ^ (-200 : ℤ) / realInProof ^ (-40 : ℤ) ≤ realInProof ^ (-31 : ℤ) := by
  have hT0Impl : 0 < realInProof := by linarith
  have coefficientNormInProof : 1 ≤ realInProof := by linarith
  have hNeInProof : realInProof ≠ 0 := hT0Impl.ne'
  have hValueNonneg_90 : 0 < IntermediateFieldFiniteDimensional_2 := by linarith
  have hp : ∀ k : ℤ, 0 < realInProof ^ k := fun k => zpow_pos hT0Impl k
  have h1 : realInProof ^ (-40 : ℤ) * (nN + instIsUltrametricDistMatrix) / 2 ≤ realInProof ^ (-34 : ℤ) := by
    have h6Impl : realInProof ^ (-40 : ℤ) * realInProof ^ (6 : ℕ) = realInProof ^ (-34 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ hNeInProof]; norm_num
    have a := mul_le_mul_of_nonneg_left hN (hp (-40)).le
    have b := mul_le_mul_of_nonneg_left hU (hp (-40)).le
    linarith
  have h2 : 12 * (β * realInProof ^ (-140 : ℤ)) / ((realInProof ^ (-40 : ℤ)) ^ 2 * IntermediateFieldFiniteDimensional_2) ≤ 12 * realInProof ^ (-60 : ℤ) := by
    have hsq : (realInProof ^ (-40 : ℤ)) ^ 2 * realInProof ^ (-60 : ℤ) = realInProof ^ (-140 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hNeInProof]; norm_num
    have hq : 0 < (realInProof ^ (-40 : ℤ)) ^ 2 * realInProof ^ (-60 : ℤ) := by
      have := hp (-40); have := hp (-60); positivity
    have hd : 0 < (realInProof ^ (-40 : ℤ)) ^ 2 * IntermediateFieldFiniteDimensional_2 := by
      have := hp (-40); positivity
    rw [div_le_iff₀ hd, ← hsq]
    have c := mul_le_mul_of_nonneg_left coeEvalRingHom hq.le
    nlinarith
  have h3 : 2 * realInProof ^ (-200 : ℤ) / realInProof ^ (-40 : ℤ) = 2 * realInProof ^ (-160 : ℤ) := by
    rw [div_eq_iff (hp _).ne', mul_assoc, ← zpow_add₀ hNeInProof]; norm_num
  have relIndexInProof_2 : realInProof ^ (-60 : ℤ) ≤ realInProof ^ (-34 : ℤ) := zpow_le_zpow_right₀ coefficientNormInProof (by norm_num)
  have hPowEqZpowLeZpowRight : realInProof ^ (-160 : ℤ) ≤ realInProof ^ (-34 : ℤ) := zpow_le_zpow_right₀ coefficientNormInProof (by norm_num)
  have h31 : realInProof ^ (3 : ℕ) * realInProof ^ (-34 : ℤ) = realInProof ^ (-31 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ hNeInProof]; norm_num
  have hc : (100 : ℝ) ^ 3 ≤ realInProof ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
  have depInProof_131 : (15 : ℝ) ≤ realInProof ^ 3 := by linarith
  have d := mul_le_mul_of_nonneg_right depInProof_131 (hp (-34)).le
  linarith

theorem mulLeExp_2 {realInProof η β : ℝ} (hT : 0 < realInProof) (hη : realInProof⁻¹ ≤ η) (hOneBound_22 : η ≤ 1) (hβ : 0 ≤ β) :
    β / (2 * realInProof) ≤ (1 - Real.exp (-η)) * β := by
  have hValueNonneg_21 : 0 < η := lt_of_lt_of_le (inv_pos.mpr hT) hη
  have hE : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have hinv : (Real.exp η)⁻¹ ≤ (1 + η)⁻¹ := inv_anti₀ (by linarith) hE
  have hk : (1 + η)⁻¹ ≤ 1 - η / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have hc : realInProof⁻¹ / 2 ≤ 1 - Real.exp (-η) := by
    rw [Real.exp_neg]; linarith
  have he : β / (2 * realInProof) = (realInProof⁻¹ / 2) * β := by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hc hβ

theorem powBoundInProof_467 {realInProof : ℝ} (hT : 2 ≤ realInProof) : 2 * realInProof ^ (-31 : ℤ) ≤ realInProof ^ (-30 : ℤ) := by
  have hT0Impl : 0 < realInProof := by linarith
  have h : realInProof ^ (-30 : ℤ) = realInProof ^ (-31 : ℤ) * realInProof := by
    rw [← zpow_add_one₀ hT0Impl.ne']; norm_num
  have hp := zpow_pos hT0Impl (-31 : ℤ)
  rw [h]; nlinarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
