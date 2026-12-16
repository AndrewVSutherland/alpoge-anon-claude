module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.ResidueConePoints.ProjectiveLinePoints.Matrix
public import P.ResidueConePoints.ProjectiveLinePoints.BinEntropyBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
namespace LeOfPowLePowLeftInvAntiTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

theorem powBoundInProof_217 {G x matrixInProof_19 R T : ℝ} {c' : ℕ} (hT : 100 ≤ T) (hEvalGtInl : T ≤ x) (hG : T ≤ G)
    (isCoprimeAlgebraMap_2 : matrixInProof_19 ≤ x ^ 2) (hR : R ≤ 3 * x ^ 6) :
    (matrixInProof_19 * G + R) + (matrixInProof_19 * G + x ^ c') + T ^ 2 + 100 ≤ 8 * G * x ^ (c' + 6) := by
  have hx1 : 1 ≤ x := by linarith
  have hG1Impl : 1 ≤ G := by linarith
  have hy2 : x ^ 2 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hPowEqPowPos_9 : x ^ 6 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hyc : x ^ c' ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hy1 : x ≤ x ^ (c' + 6) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ c' + 6 by omega)
  have hT2Impl : T ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hEvalGtInl 2
  have hy0 : 0 ≤ x ^ (c' + 6) := by positivity
  have hPowEqAeval : x ^ (c' + 6) ≤ G * x ^ (c' + 6) := le_mul_of_one_le_left hy0 hG1Impl
  have hMatrixEqMulLeMulOfNonnegRight_2 : matrixInProof_19 * G ≤ x ^ (c' + 6) * G := mul_le_mul_of_nonneg_right (isCoprimeAlgebraMap_2.trans hy2) (by linarith)
  nlinarith

theorem powBoundInProof_814 {x Q R T : ℝ} {c' : ℕ} (hT : 100 ≤ T) (hEvalGtInl : T ≤ x) (hQ : Q ≤ x ^ 6)
    (hR : R ≤ 3 * x ^ 6) : (Q + 1 + R) + x ^ c' + T + 100 ≤ 8 * x ^ (c' + 6) := by
  have hx1 : 1 ≤ x := by linarith
  have hPowEqPowPos_9 : x ^ 6 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hyc : x ^ c' ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hy1 : x ≤ x ^ (c' + 6) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ c' + 6 by omega)
  linarith

theorem addLePow_78 {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 61) : (k : ℝ) + 2 ≤ T ^ 62 := by
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hPowEqOneLePow : T ≤ T ^ 61 := by simpa using pow_le_pow_right₀ coefficientNormInProof (show 1 ≤ 61 by norm_num)
  calc (k : ℝ) + 2 ≤ 2 * T ^ 61 := by linarith
    _ ≤ T * T ^ 61 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = T ^ 62 := by ring

theorem powBoundInProof_916 {T Λ : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 61) (hΛ : T ^ 190 ≤ Λ) :
    (k + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 50 := by
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hT0Impl : 0 < T := by linarith
  have hAddLePow_4 := addLePow_78 hT hk
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h1 : ((k : ℝ) + 2) * (T ^ 190)⁻¹ ≤ 1 / 100 := by
    have hPowEqPowLePowRight_103 : 100 ≤ T ^ 128 := hT.trans (by simpa using pow_le_pow_right₀ coefficientNormInProof (show 1 ≤ 128 by norm_num))
    calc ((k : ℝ) + 2) * (T ^ 190)⁻¹ ≤ T ^ 62 * (T ^ 190)⁻¹ :=
          mul_le_mul_of_nonneg_right hAddLePow_4 (by positivity)
      _ = (T ^ 128)⁻¹ := by field_simp
      _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hPowEqPowLePowRight_103
  have h2 : ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have hk1Impl : (k : ℝ) + 1 ≤ T ^ 62 := by linarith
    have hT2Impl : T ^ 2 + 1 ≤ 2 * T ^ 2 := by nlinarith
    have hnum : ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1)) ≤ 8 * T ^ 188 := by
      calc ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1))
          ≤ T ^ 62 * (4 * (T ^ 62) ^ 2 * (2 * T ^ 2)) := by gcongr
        _ = 8 * T ^ 188 := by ring
    have hPowEqHmono_3 : 800 * T ^ 188 ≤ T ^ 190 := by
      have : (800 : ℝ) ≤ T ^ 2 := by nlinarith
      calc 800 * T ^ 188 ≤ T ^ 2 * T ^ 188 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 190 := by ring
    rw [← mul_div_assoc, div_le_iff₀ hValueNonneg_23]
    linarith
  calc ((k : ℝ) + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ)
      = ((k : ℝ) + 2) * (T ^ 190)⁻¹ + ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) := by ring
    _ ≤ 1 / 50 := by linarith

theorem matrixLePow_14 {T β G e Λ matrixInProof_19 : ℝ} {c' c k R₀ : ℕ} (hT : 100 ≤ T) (hc : 100 * c' + 100000 ≤ c) (hOneBound_45 : 1 ≤ c')
    (hβ : T ^ c ≤ β) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hGT : T ≤ G) (invAnti : (G / e) ^ 20 ≤ Λ) (htsInProof_3 : (β * T) ^ c ≤ Λ)
    (hMatrixNonneg_3 : 0 ≤ matrixInProof_19) (isCoprimeAlgebraMap_2 : matrixInProof_19 ≤ β * T ^ 2) (hk : (k : ℝ) ≤ T ^ 61) (hR₀ : (R₀ : ℝ) ≤ 3 * β * T ^ 6) :
    ((k + 2) * ((matrixInProof_19 * G + R₀) + (matrixInProof_19 * G + (β * T) ^ c') + T ^ 2 + 100)) ^ 10 ≤ Λ ∧
    ((k + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 80 ≤ Λ ∧
    1 / 10 + (k + 1) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 ∧
    (k + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have isPreconnectedInProof_12 : 1 ≤ T ^ c := one_le_pow₀ coefficientNormInProof
  have hAddBound_15 : 1 ≤ β := isPreconnectedInProof_12.trans hβ
  have hEvalGtInl : T ≤ β * T := le_mul_of_one_le_left (by linarith) hAddBound_15
  have hx1 : 1 ≤ β * T := by linarith
  have hPowEqPowLePowRight_25 : (β * T) ^ 190 ≤ Λ := (pow_le_pow_right₀ hx1 (by omega)).trans htsInProof_3
  have hPowBound_91 : T ^ 190 ≤ Λ := (pow_le_pow_left₀ (by linarith) hEvalGtInl 190).trans hPowEqPowLePowRight_25
  have hValueNonneg_23 : 0 ≤ Λ := le_trans (by positivity) hPowBound_91
  have he1 : e ≤ 1 := he.trans (inv_le_one_of_one_le₀ isPreconnectedInProof_12)
  have hG0Impl : 0 ≤ G := by linarith
  have logSc : G ≤ G / e := le_div_self hG0Impl he0 he1
  have hAddLePow_4 := addLePow_78 hT hk
  have hPowEqPowLePowLeft_10 : (k : ℝ) + 2 ≤ (β * T) ^ 62 := hAddLePow_4.trans (pow_le_pow_left₀ (by linarith) hEvalGtInl 62)
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hBBound_7 : β ≤ β ^ 2 := by nlinarith
  have hPowEqLeSelfPow_8 : β ≤ β ^ 6 := by simpa using pow_le_pow_right₀ hAddBound_15 (show 1 ≤ 6 by norm_num)
  have hPowEqPowLePowRight_37 : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ hAddBound_15 (by norm_num)
  have hT2Impl : (0 : ℝ) ≤ T ^ 2 := by positivity
  have subgroupInProof_18 : (0 : ℝ) ≤ T ^ 6 := by positivity
  have hMatrixEqBy_18 : matrixInProof_19 ≤ (β * T) ^ 2 := by
    rw [mul_pow]; exact isCoprimeAlgebraMap_2.trans (mul_le_mul_of_nonneg_right hBBound_7 hT2Impl)
  have castAddInProof_7 : (R₀ : ℝ) ≤ 3 * (β * T) ^ 6 := by
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right hPowEqLeSelfPow_8 subgroupInProof_18]
  have hQx : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this, mul_pow]; exact mul_le_mul_of_nonneg_right hPowEqPowLePowRight_37 subgroupInProof_18
  have hSubalgebraEqPowNonneg : (8 : ℝ) ≤ β * T := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS := powBoundInProof_217 (c' := c') hT hEvalGtInl hGT hMatrixEqBy_18 castAddInProof_7
    have hA0Impl : 0 ≤ ((k : ℝ) + 2) * ((matrixInProof_19 * G + R₀) + (matrixInProof_19 * G + (β * T) ^ c') + T ^ 2 + 100) := by positivity
    have hA : ((k : ℝ) + 2) * ((matrixInProof_19 * G + R₀) + (matrixInProof_19 * G + (β * T) ^ c') + T ^ 2 + 100) ≤
        G * (β * T) ^ (c' + 69) := by
      calc ((k : ℝ) + 2) * ((matrixInProof_19 * G + R₀) + (matrixInProof_19 * G + (β * T) ^ c') + T ^ 2 + 100)
          ≤ (β * T) ^ 62 * (8 * G * (β * T) ^ (c' + 6)) := by gcongr
        _ = G * (8 * (β * T) ^ (c' + 68)) := by ring
        _ ≤ G * ((β * T) * (β * T) ^ (c' + 68)) := by gcongr
        _ = G * (β * T) ^ (c' + 69) := by ring
    have hCoeffEqHu_2 := pow_le_pow_left₀ hA0Impl hA 10
    have hsq : ((G * (β * T) ^ (c' + 69)) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * (β * T) ^ (c' + 69)) ^ 10) ^ 2 = G ^ 20 * (β * T) ^ (20 * (c' + 69)) := by ring
        _ ≤ (G / e) ^ 20 * (β * T) ^ c :=
          mul_le_mul (pow_le_pow_left₀ hG0Impl logSc 20) (pow_le_pow_right₀ hx1 (by omega)) (by positivity)
            (by positivity)
        _ ≤ Λ * Λ := mul_le_mul invAnti htsInProof_3 (by positivity) hValueNonneg_23
        _ = Λ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero hValueNonneg_23 ((pow_le_pow_left₀ (by positivity) hCoeffEqHu_2 2).trans hsq)
  · have hS := powBoundInProof_814 (c' := c') hT hEvalGtInl hQx castAddInProof_7
    have hB0 : 0 ≤ ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) := by positivity
    have hB : ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
        (β * T) ^ (c' + 69) := by
      calc ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)
          ≤ (β * T) ^ 62 * (8 * (β * T) ^ (c' + 6)) := by gcongr
        _ = 8 * (β * T) ^ (c' + 68) := by ring
        _ ≤ (β * T) * (β * T) ^ (c' + 68) := by gcongr
        _ = (β * T) ^ (c' + 69) := by ring
    calc (((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 80
        ≤ ((β * T) ^ (c' + 69)) ^ 80 := pow_le_pow_left₀ hB0 hB 80
      _ = (β * T) ^ (80 * (c' + 69)) := by ring
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ hx1 (by omega)
      _ ≤ Λ := htsInProof_3
  · have h := powBoundInProof_916 hT hk hPowBound_91
    have hε0 : 0 ≤ (T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ := by positivity
    nlinarith
  · have h := powBoundInProof_916 hT hk hPowBound_91
    linarith


theorem sqrtEqPow_3 {T : ℝ} (hT : 0 < T) (n : ℕ) : Real.sqrt ((T ^ (2 * n))⁻¹) = (T ^ n)⁻¹ := by
  rw [pow_mul', ← inv_pow, Real.sqrt_sq (by positivity)]

theorem powBoundInProof_248 {T : ℝ} (hT : 1 ≤ T) {m n : ℕ} (hmn : m ≤ n) : (T ^ n)⁻¹ ≤ (T ^ m)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ hT hmn)

theorem mulLePow_16 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 600)⁻¹) :
    binEntropyBound x (3 * T ^ 2) ≤ (T ^ 122)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hx1 : x < 1 := hx.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num)))
  have hsq : Real.sqrt x ≤ (T ^ 300)⁻¹ := by
    rw [← sqrtEqPow_3 hT0Impl 300]
    exact Real.sqrt_le_sqrt hx
  have hH := BinEntropyEqNegMulLogAddNegMulLogTheory.binEntropyLeSqrt hx0 hx1
  have h1 : x * (3 * T ^ 2) ≤ 3 * (T ^ 598)⁻¹ := by
    calc x * (3 * T ^ 2) ≤ (T ^ 600)⁻¹ * (3 * T ^ 2) := by gcongr
      _ = 3 * (T ^ 598)⁻¹ := by field_simp
  have hPowEqPowLePowRight_10 : (T ^ 600)⁻¹ ≤ (T ^ 300)⁻¹ := powBoundInProof_248 coefficientNormInProof (by norm_num)
  have hPowEqPowBound_20 : (T ^ 598)⁻¹ ≤ (T ^ 300)⁻¹ := powBoundInProof_248 coefficientNormInProof (by norm_num)
  have hExpIdentity_11 : 6 * (T ^ 300)⁻¹ ≤ (T ^ 244)⁻¹ := by
    have hPowEqBy_178 : (6 : ℝ) ≤ T ^ 56 := by
      have : (100 : ℝ) ≤ T ^ 56 := le_trans hT (by simpa using pow_le_pow_right₀ coefficientNormInProof (by norm_num : 1 ≤ 56))
      linarith
    have : T ^ 300 = T ^ 244 * T ^ 56 := by ring
    rw [this, mul_inv, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (by positivity)]
    · calc 6 * (T ^ 244)⁻¹ ≤ T ^ 56 * (T ^ 244)⁻¹ := by gcongr
        _ = (T ^ 244)⁻¹ * T ^ 56 := by ring
  have hS : Real.binEntropy x + x * (3 * T ^ 2) ≤ (T ^ 244)⁻¹ := by linarith
  unfold binEntropyBound
  rw [← sqrtEqPow_3 hT0Impl 122]
  exact Real.sqrt_le_sqrt hS

theorem powBoundInProof_108 {T c : ℝ} (hT : 0 < T) {m n : ℕ} (hc : c ≤ T ^ n) :
    c * (T ^ (m + n))⁻¹ ≤ (T ^ m)⁻¹ := by
  have h1 : c * (T ^ n)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hc
  rw [pow_add, mul_inv]
  calc c * ((T ^ m)⁻¹ * (T ^ n)⁻¹) = (T ^ m)⁻¹ * (c * (T ^ n)⁻¹) := by ring
    _ ≤ (T ^ m)⁻¹ * 1 := by gcongr
    _ = (T ^ m)⁻¹ := mul_one _

theorem powBoundInProof_25 {T c : ℝ} (hT : 0 ≤ T) {m n : ℕ} (hc : c ≤ T ^ n) : c * T ^ m ≤ T ^ (n + m) := by
  rw [pow_add]; exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem cLePow_4 {T c : ℝ} (hT : 100 ≤ T) {n m : ℕ} (hc : c ≤ 100 ^ n) (hnm : n ≤ m) : c ≤ T ^ m :=
  (hc.trans (pow_le_pow_left₀ (by norm_num) hT n)).trans (pow_le_pow_right₀ (by linarith) hnm)

theorem matrixCardLeCard {T β matrixInProof_981 : ℝ} {card k : ℕ} (hT : 100 ≤ T) (hβ : T ^ 1000 ≤ β) (hk : (k : ℝ) ≤ T ^ 61)
    (hcard : (card : ℝ) ≤ T) (hValueNonneg_104 : 0 ≤ matrixInProof_981) (hLe_10 : matrixInProof_981 ≤ (T ^ 900)⁻¹) :
    matrixCard_2 (β * T ^ 2) T matrixInProof_981 (β * (T ^ 190)⁻¹) card k ≤ β ^ 2 * T ^ 30 ∧ 8 * card * matrixInProof_981 ≤ 1 / 2 := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hAddBound_15 : 1 ≤ β := le_trans (one_le_pow₀ coefficientNormInProof) hβ
  have filterInProof_54 : 0 < β := by linarith
  have hx0 : 0 ≤ 8 * (card : ℝ) * matrixInProof_981 := by positivity
  have hSubalgebraEqPowNonneg : 8 * (card : ℝ) * matrixInProof_981 ≤ 8 * (T ^ 899)⁻¹ := by
    calc 8 * (card : ℝ) * matrixInProof_981 ≤ 8 * T * (T ^ 900)⁻¹ := by gcongr
      _ = 8 * (T ^ 899)⁻¹ := by
        rw [show T ^ 900 = T * T ^ 899 by ring, mul_inv];      field_simp
  have h8Impl : 8 * (T ^ 899)⁻¹ ≤ (T ^ 600)⁻¹ :=
    powBoundInProof_108 (m := 600) (n := 299) hT0Impl (cLePow_4 (n := 1) hT (by norm_num) (by norm_num))
  have hx : 8 * (card : ℝ) * matrixInProof_981 ≤ (T ^ 600)⁻¹ := hSubalgebraEqPowNonneg.trans h8Impl
  refine ⟨?_, ?_⟩
  · have hF := mulLePow_16 hT hx0 hx
    have hk0Impl : (0 : ℝ) ≤ k := by positivity
    have hk2Impl : (k : ℝ) ^ 2 ≤ T ^ 122 := by
      calc (k : ℝ) ^ 2 ≤ (T ^ 61) ^ 2 := by gcongr
        _ = T ^ 122 := by ring
    have hInstFintypeNeZero : (k : ℝ) ^ 2 * binEntropyBound (8 * (card : ℝ) * matrixInProof_981) (3 * T ^ 2) ≤ 1 := by
      calc (k : ℝ) ^ 2 * binEntropyBound (8 * (card : ℝ) * matrixInProof_981) (3 * T ^ 2) ≤ T ^ 122 * (T ^ 122)⁻¹ := by
            gcongr; exact Real.sqrt_nonneg _
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hb2 : 0 ≤ β ^ 2 := by positivity
    have t1 : 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * binEntropyBound (8 * (card : ℝ) * matrixInProof_981) (3 * T ^ 2)) ≤
        β ^ 2 * T ^ 29 := by
      have hc : (2 * 10 ^ 4 : ℝ) * T ^ 8 ≤ T ^ 29 :=
        powBoundInProof_25 (m := 8) (n := 21) hT0Impl.le (cLePow_4 (n := 3) hT (by norm_num) (by norm_num))
      calc 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * binEntropyBound (8 * (card : ℝ) * matrixInProof_981) (3 * T ^ 2))
          ≤ 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * 2 := by gcongr; linarith
        _ = β ^ 2 * ((2 * 10 ^ 4) * T ^ 8) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr
    have hPowEqBy_308 : 100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T ≤ β ^ 2 * T ^ 29 := by
      have hc : 100 * T ^ 125 ≤ T ^ 190 := powBoundInProof_25 (m := 125) (n := 65) hT0Impl.le (cLePow_4 (n := 1) hT (by norm_num) (by norm_num))
      have hc' : 100 * T ^ 125 * (T ^ 190)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hc
      have pointsInProof_17 : (1 : ℝ) ≤ T ^ 29 := one_le_pow₀ coefficientNormInProof
      calc 100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T
          = β ^ 2 * (100 * (k : ℝ) ^ 2 * T ^ 3 * (T ^ 190)⁻¹) := by ring
        _ ≤ β ^ 2 * (100 * T ^ 122 * T ^ 3 * (T ^ 190)⁻¹) := by gcongr
        _ = β ^ 2 * (100 * T ^ 125 * (T ^ 190)⁻¹) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr; linarith
    have hPowEqBy_205 : 300 * (k : ℝ) ^ 2 * β * T ^ 3 ≤ β ^ 2 * T ^ 29 := by
      have hc : 300 * T ^ 96 ≤ T ^ 98 := powBoundInProof_25 (m := 96) (n := 2) hT0Impl.le (cLePow_4 (n := 2) hT (by norm_num) (by norm_num))
      have hPowEqLeTrans_47 : T ^ 98 ≤ β := le_trans (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) hβ
      have hc2Impl : 300 * T ^ 125 ≤ β * T ^ 29 := by
        calc 300 * T ^ 125 = (300 * T ^ 96) * T ^ 29 := by ring
          _ ≤ β * T ^ 29 := by gcongr; linarith
      calc 300 * (k : ℝ) ^ 2 * β * T ^ 3 ≤ 300 * T ^ 122 * β * T ^ 3 := by gcongr
        _ = β * (300 * T ^ 125) := by ring
        _ ≤ β * (β * T ^ 29) := by gcongr
        _ = β ^ 2 * T ^ 29 := by ring
    have t3Impl : 10 * (β * T ^ 2) ^ 2 * T ≤ β ^ 2 * T ^ 29 := by
      have hc : (10 : ℝ) * T ^ 5 ≤ T ^ 29 := powBoundInProof_25 (m := 5) (n := 24) hT0Impl.le (cLePow_4 (n := 1) hT (by norm_num) (by norm_num))
      calc 10 * (β * T ^ 2) ^ 2 * T = β ^ 2 * (10 * T ^ 5) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr
    have univPiFinset : (1 : ℝ) ≤ β ^ 2 * T ^ 29 := by
      have : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ hAddBound_15
      have pointsInProof_17 : (1 : ℝ) ≤ T ^ 29 := one_le_pow₀ coefficientNormInProof
      nlinarith
    have ltOfLeOfNeSubAddCancel : 5 * (β ^ 2 * T ^ 29) ≤ β ^ 2 * T ^ 30 := by
      have hc : (5 : ℝ) * T ^ 29 ≤ T ^ 30 := powBoundInProof_25 (m := 29) (n := 1) hT0Impl.le (by simp; linarith)
      calc 5 * (β ^ 2 * T ^ 29) = β ^ 2 * (5 * T ^ 29) := by ring
        _ ≤ β ^ 2 * T ^ 30 := by gcongr
    have key : matrixCard_2 (β * T ^ 2) T matrixInProof_981 (β * (T ^ 190)⁻¹) card k =
        10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * binEntropyBound (8 * (card : ℝ) * matrixInProof_981) (3 * T ^ 2)) +
        100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T + 300 * (k : ℝ) ^ 2 * β * T ^ 3 +
        10 * (β * T ^ 2) ^ 2 * T + 1 := by
      unfold matrixCard_2 matrixCard_3; ring
    rw [key]; linarith
  · have h1 : (T ^ 600)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      exact cLePow_4 (n := 1) hT (by norm_num) (by norm_num)
    linarith

theorem algebraicNumbersLePow_2 {T e τ AlgebraicNumbersImpl submoduleInProof_35 k q : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 100000 ≤ c) (he0 : 0 < e)
    (he : e ≤ (T ^ c)⁻¹) (hτ : τ ≤ (e / T) ^ 4) (hk0Impl : 0 ≤ k) (hk : k ≤ T ^ 61) (hq0Impl : 0 ≤ q) (hq : q ≤ T)
    (hQb : 0 < AlgebraicNumbersImpl) (polynomialCondition_12 : AlgebraicNumbersImpl * T ^ c ≤ submoduleInProof_35) : τ / 4 + (k + 2 + q) * AlgebraicNumbersImpl / submoduleInProof_35 ≤ (T ^ 900)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have isPreconnectedInProof_12 : (T ^ c)⁻¹ ≤ (T ^ 1000)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))
  have hScEqHT_2 : (T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have he1 : e ≤ 1 := he.trans hScEqHT_2
  have hEBound : e / T ≤ e := div_le_self he0.le coefficientNormInProof
  have hMulEqMulNonneg_2 : 0 ≤ e / T := by positivity
  have hLe_54 : τ ≤ e := by
    calc τ ≤ (e / T) ^ 4 := hτ
      _ ≤ (e / T) ^ 1 := pow_le_pow_of_le_one hMulEqMulNonneg_2 (hEBound.trans he1) (by norm_num)
      _ = e / T := pow_one _
      _ ≤ e := hEBound
  have hP : 0 < T ^ c := by positivity
  have inlInr : 0 < submoduleInProof_35 := lt_of_lt_of_le (by positivity) polynomialCondition_12
  have h2 : (k + 2 + q) * AlgebraicNumbersImpl / submoduleInProof_35 ≤ (k + 2 + q) * (T ^ c)⁻¹ := by
    rw [div_le_iff₀ inlInr]
    calc (k + 2 + q) * AlgebraicNumbersImpl = (k + 2 + q) * (T ^ c)⁻¹ * (AlgebraicNumbersImpl * T ^ c) := by field_simp
      _ ≤ (k + 2 + q) * (T ^ c)⁻¹ * submoduleInProof_35 := by gcongr
  have hk3 : k + 2 + q ≤ 3 * T ^ 61 := by
    have : T ≤ T ^ 61 := by simpa using pow_le_pow_right₀ coefficientNormInProof (by norm_num : 1 ≤ 61)
    linarith
  have h4 : 4 * T ^ 61 ≤ T ^ 100 := by
    have := powBoundInProof_25 (m := 61) (n := 39) hT0Impl.le (cLePow_4 (c := 4) (n := 1) hT (by norm_num) (by norm_num))
    simpa using this
  have hPowEqLeTrans_2 : (T ^ 1000)⁻¹ = (T ^ 900)⁻¹ * (T ^ 100)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  have hfin : 4 * T ^ 61 * (T ^ 1000)⁻¹ ≤ (T ^ 900)⁻¹ := by
    rw [hPowEqLeTrans_2]
    calc 4 * T ^ 61 * ((T ^ 900)⁻¹ * (T ^ 100)⁻¹) = (T ^ 900)⁻¹ * (4 * T ^ 61 * (T ^ 100)⁻¹) := by ring
      _ ≤ (T ^ 900)⁻¹ * 1 := by
        gcongr
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h4
      _ = (T ^ 900)⁻¹ := mul_one _
  have hPowEqLeSelfPow_9 : 1 ≤ T ^ 61 := one_le_pow₀ coefficientNormInProof
  have hI : 0 ≤ (T ^ 1000)⁻¹ := by positivity
  calc τ / 4 + (k + 2 + q) * AlgebraicNumbersImpl / submoduleInProof_35 ≤ (T ^ 1000)⁻¹ + 3 * T ^ 61 * (T ^ 1000)⁻¹ := by
        have a1 : τ / 4 ≤ (T ^ 1000)⁻¹ := by linarith [hLe_54.trans (he.trans isPreconnectedInProof_12)]
        have a2 : (k + 2 + q) * (T ^ c)⁻¹ ≤ 3 * T ^ 61 * (T ^ 1000)⁻¹ := by
          gcongr
        linarith
    _ ≤ 4 * T ^ 61 * (T ^ 1000)⁻¹ := by nlinarith
    _ ≤ (T ^ 900)⁻¹ := hfin

end LeOfPowLePowLeftInvAntiTheory
end ZeroFreeHalfPlane
