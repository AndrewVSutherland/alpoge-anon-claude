import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.ArithmeticEffectiveForm

namespace DeductionImpl
namespace VonMangoldtArithmeticFunctionTheory

open Complex

private lemma powLeAdd_45 (l n s L t u K A B : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hs : 54.7 ≤ s) (hL1Impl : 7.95 ≤ L) (hL2 : L ≤ 0.2 * s) (ht0Impl : 0 ≤ t) (ht : t * t = s)
    (hu : u ≤ s) (hK : 2.77 ≤ K) (hA0Impl : 0 ≤ A) (hA : A ≤ L) (hB0 : 0 ≤ B)
    (hB : B ≤ L / K - 1) :
    (s * (l * (4 / 25 * L + 5 / 2) + n * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) + 6) +
        (l + n + 1) * (L ^ 2 / 50 + 16 / 5 * L + 20) + n * (7 / 5 * s + 2 * u * L)) / L +
      33 * n + 2 / 25 * n * s +
      (4 / 25 * l + 3 / 10 * n) * (4 * s / L + 2 * t / K) +
      (5 / 2 * l + 8 * n + 6) * (8 * s / L ^ 2 + 2 * t / K ^ 2) +
      11 / 5 * n * u + (l + n + 1) * (A / 50 + 16 / 5 * B + 20 / K) + 3 ≤
    3 / 2 * s * (l + n * L) := by
  have hAbsPosIdentity : 0 < L := by linarith
  have hCoefficientNormEqMulPos : 0 < K := by linarith
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = L⁻¹ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = K⁻¹ := ⟨_, rfl⟩
  have hLLeM : L * m = 1 := by rw [hm]; exact mul_inv_cancel₀ hAbsPosIdentity.ne'
  have hKBound_3 : K * k = 1 := by rw [hk]; exact mul_inv_cancel₀ hCoefficientNormEqMulPos.ne'
  have hm0 : 0 ≤ m := by rw [hm]; exact inv_nonneg.mpr hAbsPosIdentity.le
  have hk0Impl : 0 ≤ k := by rw [hk]; exact inv_nonneg.mpr hCoefficientNormEqMulPos.le
  have hm1 : m * 7.95 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hL1Impl hm0, hLLeM]
  have hk1Impl : k * 2.77 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hK hk0Impl, hKBound_3]
  have hm2Impl : m ^ 2 * 63.2025 ≤ 1 := by nlinarith only [hm1, hm0]
  have hk2Impl : k ^ 2 * 7.6729 ≤ 1 := by nlinarith only [hk1Impl, hk0Impl]
  have hB' : B ≤ L * k - 1 := by rw [hk, ← div_eq_mul_inv]; exact hB
  have f1 : s * L * m = s := by rw [mul_assoc, hLLeM, mul_one]
  have f2 : L ^ 2 * m = L := by rw [sq, mul_assoc, hLLeM, mul_one]
  have mulOneMonomialIdentityGt : s * L ^ 2 * m = s * L := by rw [mul_assoc, f2]
  have hPowEqLeTrans_20 : u * L * m = u := by rw [mul_assoc, hLLeM, mul_one]
  have f3Impl := mul_le_mul_of_nonneg_left hm1 hs0
  have f4 := mul_le_mul_of_nonneg_left hm2Impl hs0
  have f5 := mul_le_mul_of_nonneg_left hk1Impl ht0Impl
  have pairIdentity_2 := mul_le_mul_of_nonneg_left hk2Impl ht0Impl
  have subgroupRelFderivIdentity := mul_le_mul_of_nonneg_left hk1Impl hAbsPosIdentity.le
  have hAddEqValuation_2 := mul_le_mul_of_nonneg_left hL1Impl hs0
  have ht1Impl : t * 7.39 ≤ s := by nlinarith only [sq_nonneg (t - 7.39), ht, hs]
  have g1 : 0 ≤ s * m := mul_nonneg hs0 hm0
  have g2 : 0 ≤ s * m ^ 2 := mul_nonneg hs0 (sq_nonneg m)
  have continuousLinearMapInProof : 0 ≤ t * k := mul_nonneg ht0Impl hk0Impl
  have subgroupInProof_2 : 0 ≤ t * k ^ 2 := mul_nonneg ht0Impl (sq_nonneg k)
  obtain ⟨submoduleResidueField, hClosureMembership⟩ : ∃ c : ℝ, c = s * (4 / 25 * L + 5 / 2) * m + (L ^ 2 / 50 + 16 / 5 * L + 20) * m +
      4 / 25 * (4 * s * m + 2 * t * k) + 5 / 2 * (8 * s * m ^ 2 + 2 * t * k ^ 2) +
      (A / 50 + 16 / 5 * B + 20 * k) := ⟨_, rfl⟩
  obtain ⟨addSubgroupLam, shortInProof_3⟩ : ∃ c : ℝ, c = (s * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) +
      (L ^ 2 / 50 + 16 / 5 * L + 20) + (7 / 5 * s + 2 * u * L)) * m + 33 + 2 / 25 * s +
      3 / 10 * (4 * s * m + 2 * t * k) + 8 * (8 * s * m ^ 2 + 2 * t * k ^ 2) + 11 / 5 * u +
      (A / 50 + 16 / 5 * B + 20 * k) := ⟨_, rfl⟩
  obtain ⟨C0, hC0Impl⟩ : ∃ c : ℝ, c = (s * 6 + (L ^ 2 / 50 + 16 / 5 * L + 20)) * m +
      6 * (8 * s * m ^ 2 + 2 * t * k ^ 2) + (A / 50 + 16 / 5 * B + 20 * k) + 3 := ⟨_, rfl⟩
  have fromBlocksIdentity : submoduleResidueField ≤ 3 / 2 * s := by
    rw [hClosureMembership]; linarith
  have normIff : addSubgroupLam + C0 ≤ 3 / 2 * s * L := by
    rw [shortInProof_3, hC0Impl]; linarith
  have b0Impl : 0 ≤ C0 := by
    rw [hC0Impl]; linarith
  have hn0Impl : 0 ≤ n := by linarith
  have q1Impl := mul_le_mul_of_nonneg_left fromBlocksIdentity hl
  have q2Impl := mul_le_mul_of_nonneg_left normIff hn0Impl
  have q3Impl := mul_le_mul_of_nonneg_right hn b0Impl
  calc _ = l * submoduleResidueField + n * addSubgroupLam + C0 := by rw [hClosureMembership, shortInProof_3, hC0Impl, hm, hk]; ring
    _ ≤ 3 / 2 * s * (l + n * L) := by linarith   only [q1Impl, q2Impl, q3Impl]

theorem logBound_351 (l n x : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n) (hx : 3000 ≤ x) :
    arithmeticEffectiveForm_6 l n x ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hs : 54.7 ≤ √x := by nlinarith
  have hLogIdentity_3 := Real.log_two_gt_d9
  have hK : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hL1Impl : 7.95 ≤ Real.log x := by
    have hLogEqLogLeLog_13 : Real.log 3000 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hp : Real.log ((2 : ℝ) ^ 115) ≤ Real.log ((3000 : ℝ) ^ 10) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hp
    push_cast at hp
    linarith
  have ht0Impl : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
  have ht : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = √x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have hPowEqBy_422 : x ^ (1 / 4 : ℝ) * 7.39 ≤ √x := by
    nlinarith only [sq_nonneg (x ^ (1 / 4 : ℝ) - 7.39), ht, hs]
  have hBlockTriangularEqBy : Real.log x = 4 * Real.log (x ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hx0]; ring
  have htposImpl : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hLogIdentity_19 : Real.log (x ^ (1 / 4 : ℝ)) * Real.exp 1 ≤ x ^ (1 / 4 : ℝ) := by
    have h := Real.add_one_le_exp (Real.log (x ^ (1 / 4 : ℝ)) - 1)
    rw [Real.exp_sub, Real.exp_log htposImpl] at h
    rw [← le_div_iff₀ (Real.exp_pos 1)]
    linarith
  have he := Real.exp_one_gt_d9
  have hlt0 : 0 ≤ Real.log (x ^ (1 / 4 : ℝ)) := by linarith
  have hL2 : Real.log x ≤ 0.2 * √x := by
    have := mul_le_mul_of_nonneg_left he.le hlt0
    linarith
  have hu : x ^ (1 / 3 : ℝ) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hKEqPeriodPair : 2.77 ≤ Real.log 16 := by rw [hK]; linarith
  have hA0Impl : 0 ≤ Real.log (x / 16) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hA : Real.log (x / 16) ≤ Real.log x := Real.log_le_log (by positivity) (by linarith)
  have hKL : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hB0 : 0 ≤ Real.log (Real.log x / Real.log 16) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hB : Real.log (Real.log x / Real.log 16) ≤ Real.log x / Real.log 16 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  unfold arithmeticEffectiveForm_6
  exact powLeAdd_45 l n (√x) (Real.log x) (x ^ (1 / 4 : ℝ)) (x ^ (1 / 3 : ℝ))
    (Real.log 16) (Real.log (x / 16)) (Real.log (Real.log x / Real.log 16)) hl hn hs hL1Impl hL2
    ht0Impl ht hu hKEqPeriodPair hA0Impl hA hB0 hB

end VonMangoldtArithmeticFunctionTheory
end DeductionImpl
