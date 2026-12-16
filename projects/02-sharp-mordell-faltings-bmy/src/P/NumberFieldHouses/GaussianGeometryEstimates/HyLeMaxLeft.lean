import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesIntegralIdentityCondition
import P.NumberFieldHouses.GaussianGeometryEstimates.SubBound

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesIntegralIdentityCondition_2

theorem logLogPos_7 (ℓ hMap_8 : Nat.Primes) :
    |(if hMap_8 = ℓ then (-1 : ℝ) else 0)| ≤ (Real.log ℓ)⁻¹ * Real.log hMap_8 := by
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  split_ifs with e
  · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
  · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))

end PrimesIntegralIdentityCondition_2

theorem hyLeMaxLeft (merge : SubPrimesCondition) (sup : SummableNeTopOfTsumNeTopTheory.PrimesSubCondition_7) : PrimesIntegralIdentityCondition_2 := by
  classical
  intro A y z δ R hδ xEqZero subringInProof_8 hy hz ℓ n hn
  have hy' := (hy.lowNegLeNeg (le_max_left R δ)).leOrGtNegDiv hδ
  have hz' := (hz.lowNegLeNeg (le_max_left R δ)).leOrGtNegDiv hδ
  have h := merge A hδ (le_max_right R δ) xEqZero subringInProof_8 (hy.lowNegLeNeg (le_max_left R δ))
    (hz.lowNegLeNeg (le_max_left R δ)) (fun S => A.B.grpOverPrimes ℓ S n) (CardIocSumNonposTheory.subEqZero_5 A ℓ n)
    (fun hMap_8 => if hMap_8 = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (PrimesIntegralIdentityCondition_2.logLogPos_7 ℓ) 0 le_rfl
    fun S S' hS hS' => by
      simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq]
      linarith [sup A ℓ S S' n hS hS']
  simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq, mul_zero, sub_zero] at h
  have top := CardIocSumNonposTheory.subEqZero_4 A ℓ hn
  rw [CardIocSumNonposTheory.stepIdentity_5 A ℓ xEqZero.1 hn, CardIocSumNonposTheory.stepIdentity_5 A ℓ subringInProof_8.1 hn,
    CardIocSumNonposTheory.stepIdentity_5 A ℓ (xEqZero.box subringInProof_8).1 hn,
    hy'.stepEqIoc hδ (fun S => A.B.grpOverPrimes ℓ S n) (CardIocSumNonposTheory.subEqZero_5 A ℓ n) top le_rfl,
    hz'.stepEqIoc hδ (fun S => A.B.grpOverPrimes ℓ S n) (CardIocSumNonposTheory.subEqZero_5 A ℓ n) top le_rfl,
    (hy'.box hδ hz').stepEqIoc hδ (fun S => A.B.grpOverPrimes ℓ S n) (CardIocSumNonposTheory.subEqZero_5 A ℓ n) top
      (r := 2 * ⌊max R δ / δ⌋₊) (by push_cast; linarith)]
  rw [Finset.sum_add_distrib, mul_add] at h
  push_cast
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory
