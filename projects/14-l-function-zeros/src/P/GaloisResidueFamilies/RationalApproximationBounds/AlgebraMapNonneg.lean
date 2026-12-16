module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.NestShrinkNestData

namespace NumberFieldLogHeightCondition

theorem logNonneg_107 {N T G' e' c x : ℝ} (hN : 1 ≤ N) (hT : 100 ≤ T) (hOneBound_40 : 1 ≤ G') (he'0 : 0 < e')
    (logSc : Real.log (G' / e') ≤ T) (cardInProof_125 : N ≤ Real.exp T) (hc0 : 0 ≤ c) (hc : c ≤ 16) (hx1 : 1 ≤ x)
    (hx : x ≤ c * N ^ 2 * (G' / e')) : 0 ≤ Real.log x ∧ Real.log x ≤ 4 * T := by
  refine ⟨Real.log_nonneg hx1, ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hE : T + 1 ≤ Real.exp T := Real.add_one_le_exp T
  have hq0Impl : 0 ≤ G' / e' := div_nonneg (by linarith) he'0.le
  have hq : G' / e' ≤ Real.exp T := (Real.log_le_iff_le_exp (div_pos (by linarith) he'0)).1 logSc
  have hN2 : N ^ 2 ≤ Real.exp T ^ 2 := pow_le_pow_left₀ (by linarith) cardInProof_125 2
  have h4 : Real.exp (4 * T) = Real.exp T * Real.exp T ^ 2 * Real.exp T := by
    rw [show 4 * T = T + T + T + T by ring, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [h4]
  calc x ≤ c * N ^ 2 * (G' / e') := hx
    _ ≤ Real.exp T * Real.exp T ^ 2 * Real.exp T :=
      mul_le_mul (mul_le_mul (by linarith) hN2 (by positivity) (by positivity)) hq hq0Impl (by positivity)

theorem evalIff {algebraMapInProof N T G G' : ℝ} (hAlgebraMapLeT : 1 ≤ algebraMapInProof) (hN : 1 ≤ N) (coefficientNormInProof : 1 ≤ T) (hOneBound_40 : 1 ≤ G')
    (hG : (50 * algebraMapInProof * N ^ 2 * T) ^ 2 * G' ≤ G) :
    2500 * (N * (algebraMapInProof * N ^ 2 * T * G')) ≤ G ∧ 2500 * (algebraMapInProof * N ^ 2 * T * G') ≤ G ∧ N ≤ G ∧
      200000 * (algebraMapInProof * N ^ 7 * G' * (algebraMapInProof * N ^ 2 * T * G')) ≤ G ^ 3 := by
  have inlInr : 0 ≤ N := by linarith
  have hMulZeroDistinct : 0 ≤ G' := by linarith
  have hcTImpl : 1 ≤ algebraMapInProof * T := one_le_mul_of_one_le_of_one_le hAlgebraMapLeT coefficientNormInProof
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hPowEqOneLePow_98 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have hP1 : 1 ≤ algebraMapInProof * N ^ 2 * T := by
    linarith [mul_nonneg (sub_nonneg.2 hcTImpl) (sub_nonneg.2 hPowEqOneLePow_98)]
  have hPN : N ≤ algebraMapInProof * N ^ 2 * T := by linarith [mul_nonneg (sq_nonneg N) (sub_nonneg.2 hcTImpl)]
  have hK1 : 1 ≤ algebraMapInProof * N ^ 2 * T * G' := by
    linarith [mul_nonneg (sub_nonneg.2 hP1) (sub_nonneg.2 hOneBound_40)]
  have hK0 : 0 ≤ algebraMapInProof * N ^ 2 * T * G' := by linarith
  have hGK : 2500 * (algebraMapInProof * N ^ 2 * T) * (algebraMapInProof * N ^ 2 * T * G') ≤ G := by linarith
  have hAlgebraMapEqBy_73 : 2500 * (N * (algebraMapInProof * N ^ 2 * T * G')) ≤ G := by
    linarith [mul_le_mul_of_nonneg_right hPN hK0]
  have encodeInProof_9 : N ≤ G := by linarith [mul_le_mul_of_nonneg_left hK1 inlInr, mul_nonneg inlInr hK0]
  have hG0Impl : 0 ≤ G := by linarith
  have hAlgebraMapEqBy_56 : 0 ≤ 2500 * (algebraMapInProof * N ^ 2 * T) * (algebraMapInProof * N ^ 2 * T * G') := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ algebraMapInProof * N ^ 2 * T) hK0]
  have hClosedBallMembership : 0 ≤ N ^ 7 * G' * (algebraMapInProof * N ^ 2 * T * G') := mul_nonneg (mul_nonneg (pow_nonneg inlInr 7) hMulZeroDistinct) hK0
  have h1 := mul_le_mul (mul_le_mul hGK hGK hAlgebraMapEqBy_56 hG0Impl) encodeInProof_9 inlInr (mul_nonneg hG0Impl hG0Impl)
  have h2 : algebraMapInProof ≤ algebraMapInProof ^ 3 * T ^ 3 := by
    have : 1 ≤ algebraMapInProof ^ 2 * T ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hAlgebraMapLeT) (one_le_pow₀ coefficientNormInProof)
    linarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ algebraMapInProof)]
  have h3 := mul_le_mul_of_nonneg_right h2 hClosedBallMembership
  have h4 : 0 ≤ algebraMapInProof ^ 3 * T ^ 3 * (N ^ 7 * G' * (algebraMapInProof * N ^ 2 * T * G')) := mul_nonneg (by positivity) hClosedBallMembership
  refine ⟨hAlgebraMapEqBy_73, by linarith [mul_le_mul_of_nonneg_right hP1 hK0], encodeInProof_9, ?_⟩
  linarith [h1, h3, h4]

theorem borelSecond {d algebraMapInProof N T G e Λ G' A H₁ M₂ H₂ : ℝ} (hd1Impl : 1 ≤ d) (hdc : d ≤ algebraMapInProof) (hN : 1 ≤ N)
    (hT : 100 ≤ T) (hIndepGt : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (hOneBound_40 : 1 ≤ G')
    (hG : (50 * algebraMapInProof * N ^ 2 * T) ^ 2 * G' ≤ G) (hA0Impl : 0 ≤ A) (hA : A ≤ 3 * N * G') (hValueNonneg_94 : 0 ≤ H₁)
    (hH₁ : H₁ ≤ 13 * (algebraMapInProof * N ^ 2 * T * G')) (hValueNonneg_172 : 0 ≤ M₂) (hM₂ : M₂ ≤ 8 * N ^ 2 * G') (hValueNonneg_116 : 0 ≤ H₂)
    (hH₂ : H₂ ≤ 45 * N * (algebraMapInProof * N ^ 2 * T * G')) :
    d * (8 * A * N ^ 3 * H₁) / (e / (4 * N)) ^ 3 ≤ Λ ∧ d * (8 * M₂ * N ^ 3 * H₂) / (e / 4) ^ 3 ≤ Λ ∧
      2 * M₂ ≤ G ∧ H₂ ≤ G := by
  have hAlgebraMapLeT : 1 ≤ algebraMapInProof := hd1Impl.trans hdc
  have coefficientNormInProof : 1 ≤ T := by linarith
  have inlInr : 0 ≤ N := by linarith
  have hMulZeroDistinct : 0 ≤ G' := by linarith
  obtain ⟨hAlgebraMapEqBy_73, hGK, encodeInProof_9, toIntegerInProof⟩ := evalIff hAlgebraMapLeT hN coefficientNormInProof hOneBound_40 hG
  have hcTImpl : 1 ≤ algebraMapInProof * T := one_le_mul_of_one_le_of_one_le hAlgebraMapLeT coefficientNormInProof
  have hK0 : 0 ≤ algebraMapInProof * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left hcTImpl (mul_nonneg (sq_nonneg N) hMulZeroDistinct), mul_nonneg (sq_nonneg N) hMulZeroDistinct]
  have hG0Impl : 0 ≤ G := by linarith
  have hY0Impl : 0 ≤ algebraMapInProof * N ^ 7 * G' * (algebraMapInProof * N ^ 2 * T * G') :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg inlInr 7)) hMulZeroDistinct) hK0
  have hT' : 1 / T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hLeDivIffIdentity_7 : 1 ≤ G / e := by rw [le_div_iff₀ he]; linarith
  have hfin : ∀ X : ℝ, X ≤ G ^ 3 → X / e ^ 3 ≤ Λ := fun X hX =>
    calc X / e ^ 3 ≤ G ^ 3 / e ^ 3 := div_le_div_of_nonneg_right hX (pow_pos he 3).le
      _ = (G / e) ^ 3 := (div_pow G e 3).symm
      _ ≤ (G / e) ^ 20 := pow_le_pow_right₀ hLeDivIffIdentity_7 (by norm_num)
      _ ≤ Λ := hΛ
  have hMulEqMulNonneg_91 : 0 ≤ 3 * N * G' := by have := mul_nonneg inlInr hMulZeroDistinct; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have s1 := mul_le_mul hA hH₁ hValueNonneg_94 hMulEqMulNonneg_91
    have s2 : 8 * A * N ^ 3 * H₁ ≤ 8 * (3 * N * G') * N ^ 3 * (13 * (algebraMapInProof * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg inlInr 3)]
    have s0 : 0 ≤ 8 * A * N ^ 3 * H₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA0Impl) (pow_nonneg inlInr 3)) hValueNonneg_94
    have s3Impl := mul_le_mul hdc s2 s0 (by linarith)
    have s4Impl := mul_le_mul_of_nonneg_right s3Impl (pow_nonneg (by linarith : (0 : ℝ) ≤ 4 * N) 3)
    linarith [s4Impl, toIntegerInProof, hY0Impl]
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have hM0Impl : 0 ≤ 8 * N ^ 2 * G' := by have := mul_nonneg (sq_nonneg N) hMulZeroDistinct; linarith
    have s1 := mul_le_mul hM₂ hH₂ hValueNonneg_116 hM0Impl
    have s2 : 8 * M₂ * N ^ 3 * H₂ ≤
        8 * (8 * N ^ 2 * G') * N ^ 3 * (45 * N * (algebraMapInProof * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg inlInr 3)]
    have s0 : 0 ≤ 8 * M₂ * N ^ 3 * H₂ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hValueNonneg_172) (pow_nonneg inlInr 3)) hValueNonneg_116
    have s3Impl := mul_le_mul hdc s2 s0 (by linarith)
    have s4Impl := mul_le_mul_of_nonneg_right s3Impl (by norm_num : (0 : ℝ) ≤ 4 ^ 3)
    have hLe_77 : 0 ≤ algebraMapInProof * N ^ 6 * G' * (algebraMapInProof * N ^ 2 * T * G') := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ algebraMapInProof) (pow_nonneg inlInr 6)) hMulZeroDistinct) hK0
      linarith
    have h6Impl := mul_le_mul_of_nonneg_left hN hLe_77
    linarith [s4Impl, toIntegerInProof, hY0Impl, h6Impl]
  · linarith [mul_le_mul_of_nonneg_left hcTImpl (mul_nonneg (sq_nonneg N) hMulZeroDistinct)]
  · linarith [mul_nonneg inlInr hK0]

theorem rootInProof {d algebraMapInProof N T G' L₁ L₂ : ℝ} (hd1Impl : 1 ≤ d) (hdc : d ≤ algebraMapInProof) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (hOneBound_40 : 1 ≤ G') (h1a : 0 ≤ L₁) (h1b : L₁ ≤ 4 * T) (h2aImpl : 0 ≤ L₂) (h2b : L₂ ≤ 4 * T) :
    0 ≤ N * (G' + 2) ∧ N * (G' + 2) ≤ 3 * N * G' ∧
    0 ≤ N * G' + algebraMapInProof * N * (N * (G' + 2)) * L₁ ∧
    N * G' + algebraMapInProof * N * (N * (G' + 2)) * L₁ ≤ 13 * (algebraMapInProof * N ^ 2 * T * G') ∧
    0 ≤ N * (2 * (N * (G' + 2)) + 2) ∧ N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' ∧
    0 ≤ N * (N * G' + algebraMapInProof * N * (N * (G' + 2)) * L₁) + algebraMapInProof * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ∧
    N * (N * G' + algebraMapInProof * N * (N * (G' + 2)) * L₁) + algebraMapInProof * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ≤
      45 * N * (algebraMapInProof * N ^ 2 * T * G') := by
  have inlInr : 0 ≤ N := by linarith
  have hMulZeroDistinct : 0 ≤ G' := by linarith
  have hAlgebraMapLeT : 0 ≤ algebraMapInProof := by linarith
  have cardInProof_126 : 0 ≤ algebraMapInProof * N := mul_nonneg hAlgebraMapLeT inlInr
  have hMulEqMulNonneg_91 : 0 ≤ N * G' := mul_nonneg inlInr hMulZeroDistinct
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN inlInr]
  have hPowEqMulLeMulOfNonnegLeft_14 : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left hOneBound_40 (sq_nonneg N)]
  have hPowEqMulNonneg_25 : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) hMulZeroDistinct
  have hcTImpl : 1 ≤ algebraMapInProof * T := one_le_mul_of_one_le_of_one_le (hd1Impl.trans hdc) (by linarith)
  have hK : N ^ 2 * G' ≤ algebraMapInProof * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left hcTImpl hPowEqMulNonneg_25]
  have hA0Impl : 0 ≤ N * (G' + 2) := by linarith
  have hA : N * (G' + 2) ≤ 3 * N * G' := by linarith [mul_le_mul_of_nonneg_left hOneBound_40 inlInr]
  have hI0 : 0 ≤ algebraMapInProof * N * (N * (G' + 2)) * L₁ := mul_nonneg (mul_nonneg cardInProof_126 hA0Impl) h1a
  have hValueNonneg_94 : 0 ≤ N * G' + algebraMapInProof * N * (N * (G' + 2)) * L₁ := by linarith
  have hH₁ : N * G' + algebraMapInProof * N * (N * (G' + 2)) * L₁ ≤ 13 * (algebraMapInProof * N ^ 2 * T * G') := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hA cardInProof_126) h1b h1a
      (by linarith [mul_nonneg cardInProof_126 hMulEqMulNonneg_91])
    linarith [mul_le_mul_of_nonneg_right hNN hMulZeroDistinct]
  have hValueNonneg_172 : 0 ≤ N * (2 * (N * (G' + 2)) + 2) := by linarith [sq_nonneg N]
  have hM₂ : N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' := by linarith
  have hSqrtEqMulNonneg_3 : 0 ≤ algebraMapInProof * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ := mul_nonneg (mul_nonneg cardInProof_126 hValueNonneg_172) h2aImpl
  refine ⟨hA0Impl, hA, hValueNonneg_94, hH₁, hValueNonneg_172, hM₂, by linarith [mul_nonneg inlInr hValueNonneg_94], ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hH₁ inlInr
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hM₂ cardInProof_126) h2b h2aImpl (by linarith [mul_nonneg cardInProof_126 hPowEqMulNonneg_25])
  linarith

end NumberFieldLogHeightCondition

theorem algebraMapNonneg_3 {d algebraMapInProof N T G e Λ G' e' : ℝ} (hd1Impl : 1 ≤ d) (hdc : d ≤ algebraMapInProof) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (hIndepGt : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (hOneBound_40 : 1 ≤ G') (he'0 : 0 < e')
    (cardInProof_134 : e' ≤ 1) (logSc : Real.log (G' / e') ≤ T) (cardInProof_125 : N ≤ Real.exp T)
    (hG : (50 * algebraMapInProof * N ^ 2 * T) ^ 2 * G' ≤ G) :
    0 ≤ N * G' + algebraMapInProof * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)) ∧
    d * (8 * (N * (G' + 2)) * N ^ 3 *
        (N * G' + algebraMapInProof * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))) /
      (e / (4 * N)) ^ 3 ≤ Λ ∧
    d * (8 * (N * (2 * (N * (G' + 2)) + 2)) * N ^ 3 *
        (N * (N * G' + algebraMapInProof * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
          algebraMapInProof * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e'))) /
      (e / 4) ^ 3 ≤ Λ ∧
    2 * (N * (2 * (N * (G' + 2)) + 2)) ≤ G ∧
    N * (N * G' + algebraMapInProof * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
        algebraMapInProof * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') ≤ G := by
  have inlInr : 0 ≤ N := by linarith
  have hMulZeroDistinct : 0 ≤ G' := by linarith
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN inlInr]
  have hPowEqOneLePow_98 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have hPowEqMulLeMulOfNonnegLeft_14 : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left hOneBound_40 (sq_nonneg N)]
  have hPowEqMulNonneg_25 : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) hMulZeroDistinct
  have hLtOfLeOfLtIdentity_8 : 1 ≤ 2 * (N * (G' + 2)) / (e' / N) := by
    rw [div_div_eq_mul_div, le_div_iff₀ he'0]; linarith
  have hPowEqBy_197 : 2 * (N * (G' + 2)) / (e' / N) ≤ 6 * N ^ 2 * (G' / e') := by
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  have hAddEqBy_117 : 1 ≤ 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' := by
    rw [le_div_iff₀ he'0]; linarith
  have hPowEqBy_279 : 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' ≤ 16 * N ^ 2 * (G' / e') := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  obtain ⟨h1a, h1b⟩ := NumberFieldLogHeightCondition.logNonneg_107 hN hT hOneBound_40 he'0 logSc cardInProof_125 (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num) hLtOfLeOfLtIdentity_8 hPowEqBy_197
  obtain ⟨h2aImpl, h2b⟩ := NumberFieldLogHeightCondition.logNonneg_107 hN hT hOneBound_40 he'0 logSc cardInProof_125 (by norm_num : (0 : ℝ) ≤ 16)
    (by norm_num) hAddEqBy_117 hPowEqBy_279
  generalize Real.log (2 * (N * (G' + 2)) / (e' / N)) = L₁ at h1a h1b ⊢
  generalize Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') = L₂ at h2aImpl h2b ⊢
  obtain ⟨hA0Impl, hA, hValueNonneg_94, hH₁, hValueNonneg_172, hM₂, hValueNonneg_116, hH₂⟩ := NumberFieldLogHeightCondition.rootInProof hd1Impl hdc hN hT hOneBound_40 h1a h1b h2aImpl h2b
  exact ⟨hValueNonneg_94, NumberFieldLogHeightCondition.borelSecond hd1Impl hdc hN hT hIndepGt he he1 hΛ hOneBound_40 hG hA0Impl hA hValueNonneg_94 hH₁ hValueNonneg_172 hM₂ hValueNonneg_116 hH₂⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.NestShrinkNestData
