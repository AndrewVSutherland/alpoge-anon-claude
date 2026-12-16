module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

theorem kLeLog {S L l P k : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (hBallMembership : L ^ 40 ≤ S) (hl : S ^ 60 ≤ l)
    (hValueNonneg_30 : l ^ 2 ≤ P) (hLogLeS : Real.log P ≤ L) (hk3 : 3 ≤ k) (hKStrictBound : k ≤ L ^ 2) :
    k ≤ P ∧ 2 * l < P ∧ 4 * k * l * √(Real.log P) / P ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * L ^ 2 + 6 ≤ S ^ 7 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hL1Impl : (1 : ℝ) ≤ L := by linarith
  have hPowEqLeTrans_111 : L ^ 2 ≤ S := le_trans (pow_le_pow_right₀ hL1Impl (by norm_num)) hBallMembership
  have hPowEqLeTrans_81 : L ^ 3 ≤ S := le_trans (pow_le_pow_right₀ hL1Impl (by norm_num)) hBallMembership
  have hPowEqLeSelfPow_32 : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
  have hPowEqLeSelfPow_59 : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
  have hLogEqMulNonneg_3 : 4 * S ^ 2 ≤ S ^ 60 := by
    have h : S ^ 60 = S ^ 58 * S ^ 2 := by ring
    rw [h]
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ S) 2]
  have toBlocksInProof_2 : 4 * S ^ 2 ≤ l := le_trans hLogEqMulNonneg_3 hl
  have hLogEqBy_19 : 100 ≤ l := by nlinarith
  have hAlgebraMapNeZero : 0 < l := by linarith
  have hll : l ≤ l ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hP0 : 0 < P := by linarith
  have hLogNonneg : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hsq : √(Real.log P) ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have existsDenCast : 4 * k * √(Real.log P) ≤ l := by
    have h : k * √(Real.log P) ≤ L ^ 2 * L :=
      mul_le_mul hKStrictBound hsq (Real.sqrt_nonneg _) (by positivity)
    have h3 : L ^ 2 * L = L ^ 3 := by ring
    nlinarith
  refine ⟨by linarith, by nlinarith, ?_, ?_, ?_⟩
  · rw [div_le_one hP0]
    calc 4 * k * l * √(Real.log P) = l * (4 * k * √(Real.log P)) := by ring
      _ ≤ l * l := mul_le_mul_of_nonneg_left existsDenCast hAlgebraMapNeZero.le
      _ = l ^ 2 := by ring
      _ ≤ P := hValueNonneg_30
  · rw [inv_eq_one_div, div_le_div_iff₀ hAlgebraMapNeZero (by positivity)]
    linarith
  · have h2 : 10000 ≤ S ^ 2 := by nlinarith
    have h6Impl : S ^ 2 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
    have h7 : S ^ 7 = S ^ 6 * S := by ring
    rw [h7]
    nlinarith

end ZeroFreeHalfPlane
