module
public import P.GaloisPrimeEstimates.PrimeDigitElements.Small
import P.GaloisPrimeEstimates.PrimeDigitElements.MulLePow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.PowLePowRightLeSelfPowTheory
open ZeroFreeHalfPlane

theorem tLePow {T β Λ : ℝ} {a cH aH c : ℕ} (hTBound_2 : 100 ≤ T) (hPowBound_72 : T ^ c ≤ β) (hΛ : (β * T) ^ c ≤ Λ)
    (haHImpl : aH = a * cH) (ha : 1 ≤ a) (hc : 20 * (aH + 2 * a) ≤ c) (hc4Impl : 4 * (a + 1) ≤ c) :
    T ≤ (β * T ^ a) ^ (cH + 1) ∧ (T ^ a)⁻¹ ≤ 1 / T ∧ β⁻¹ ≤ ((T ^ a)⁻¹ / T) ^ 4 ∧
      ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ^ 20 ≤ Λ ∧ (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hT0Impl : 0 < T := by linarith
  have hAddBound_15 : 1 ≤ β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have logInProof_149 : 1 ≤ β * T := by nlinarith
  have hMaxIdentity : ∀ m, m ≤ c → T ^ m ≤ β := fun m hm => (pow_le_pow_right₀ coefficientNormInProof hm).trans hPowBound_72
  have hEqInProof_37 : T ≤ T ^ a := le_self_pow₀ coefficientNormInProof (by omega)
  have hPowEqPowBound_4 : β * T ^ a ≤ (β * T) ^ a := PowLePowRightLeSelfPowTheory.powBoundInProof_25 hAddBound_15 hT0Impl.le (by omega)
  have hPowEqOneLeMulOfOneLeOfOneLe_2 : 1 ≤ β * T ^ a := one_le_mul_of_one_le_of_one_le hAddBound_15 (coefficientNormInProof.trans hEqInProof_37)
  have hAlgebraMapEqMvPolynomial : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) := by gcongr
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, haHImpl]; ring_nf
  have hPowEqBy_74 : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + 2 * a) := by
    have h2 : T ^ a ≤ (β * T) ^ a := by
      gcongr; exact le_mul_of_one_le_left hT0Impl.le hAddBound_15
    calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a := by gcongr
      _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  refine ⟨(hEqInProof_37.trans (le_mul_of_one_le_left (by positivity) hAddBound_15)).trans (le_self_pow₀ hPowEqOneLeMulOfOneLeOfOneLe_2 (by omega)),
    by rw [one_div]; exact inv_anti₀ hT0Impl hEqInProof_37, ?_, ?_, hAlgebraMapEqMvPolynomial⟩
  · have h : ((T ^ a)⁻¹ / T) ^ 4 = (T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (hMaxIdentity _ hc4Impl)
  · rw [div_inv_eq_mul]
    calc ((β * T ^ a) ^ (cH + 1) * T ^ a) ^ 20 ≤ ((β * T) ^ (aH + 2 * a)) ^ 20 := by gcongr
      _ = (β * T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ logInProof_149 hc
      _ ≤ Λ := hΛ

theorem powLeMax_10 {T β Λ G e : ℝ} {Cc ddImpl c : ℕ} (hTBound_2 : 100 ≤ T) (hPowBound_72 : T ^ c ≤ β)
    (hΛ : (β * T) ^ c ≤ Λ) (hG : T ≤ G) (he0 : 0 < e) (invAnti : (G / e) ^ 20 ≤ Λ) (hee : e ≤ (T ^ (20 * Cc))⁻¹)
    (hdd : 20 ≤ ddImpl) (hc : 20 * (ddImpl + 20 * Cc) ≤ c) (hc4Impl : 4 * (20 * Cc + 20) ≤ c) (hCc : 1 ≤ Cc) :
    T ^ 20 ≤ max G ((β * T) ^ ddImpl) ∧ (T ^ (20 * Cc))⁻¹ ≤ 1 / T ^ 20 ∧
      β⁻¹ ≤ ((T ^ (20 * Cc))⁻¹ / T ^ 20) ^ 4 ∧ (max G ((β * T) ^ ddImpl) / (T ^ (20 * Cc))⁻¹) ^ 20 ≤ Λ := by
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hT0Impl : 0 < T := by linarith
  have hAddBound_15 : 1 ≤ β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have logInProof_149 : 1 ≤ β * T := by nlinarith
  have hPowIdentity_102 : 0 < T ^ 20 := by positivity
  have hTsubC : T ^ 20 ≤ T ^ (20 * Cc) := pow_le_pow_right₀ coefficientNormInProof (by omega)
  refine ⟨?_, by rw [one_div]; exact inv_anti₀ hPowIdentity_102 hTsubC, ?_, ?_⟩
  · refine le_max_of_le_right ?_
    calc T ^ 20 ≤ (β * T) ^ 20 := by gcongr; exact le_mul_of_one_le_left hT0Impl.le hAddBound_15
      _ ≤ (β * T) ^ ddImpl := pow_le_pow_right₀ logInProof_149 hdd
  · have h : ((T ^ (20 * Cc))⁻¹ / T ^ 20) ^ 4 = (T ^ (4 * (20 * Cc + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ coefficientNormInProof hc4Impl).trans hPowBound_72)
  · rcases le_total G ((β * T) ^ ddImpl) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : T ^ (20 * Cc) ≤ (β * T) ^ (20 * Cc) := by
        gcongr; exact le_mul_of_one_le_left hT0Impl.le hAddBound_15
      calc ((β * T) ^ ddImpl * T ^ (20 * Cc)) ^ 20 ≤ ((β * T) ^ ddImpl * (β * T) ^ (20 * Cc)) ^ 20 := by gcongr
        _ = (β * T) ^ (20 * (ddImpl + 20 * Cc)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ logInProof_149 hc
        _ ≤ Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ invAnti
      have hG0Impl : 0 ≤ G := by linarith
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hG0Impl he0 hee) 20

end ZeroFreeHalfPlane.Field.QuantitativeImpl.PowLePowRightLeSelfPowTheory
