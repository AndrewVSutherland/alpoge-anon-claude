module

public import P.EntropyEstimates.ScaleWindowEstimates.RpowOneZMod
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeSqrt
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.ResidueGeometry.UnipotentAveraging.DistBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.OneDivPosApproxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

set_option maxHeartbeats 800000 in
theorem indepIffIndep (w : ZeroFreeHalfPlane.PairMemDomUpperData) (s : UltrafilterTendstoAtTopRepData) {a : ℕ → ℝ → ℝ≥0} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q]
    (hG : s.T ^ 20 ≤ s.G) (he : s.e ≤ (s.T ^ 2)⁻¹) (differentiableOnEqExp : Real.log Q₀ ≤ s.T / 2)
    (J₀ : w.AtTopMeasureCondition s Q₀ a) (B₀ : MixedSampleSpace → ZMod Q₀) (X : MixedSampleSpace → ZMod q) (hBX : IsUniformLocal (pairVariables B₀ X)) :
    w.IsHomogeneousSubalgebraCondition (projFixedByStabilizer X (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀)) (s.G ^ 10) (s.G ^ 10) (1 / s.T) := by
  obtain ⟨hB, hX, hi⟩ := indepIff.1 hBX
  have hV : IsUniformLocal (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) :=
    (Indep.mvPolynomialDvdAeval hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)).1
  set T := s.T with hTdef
  set G := s.G with hGdef
  have hT : 100 ≤ T := s.tEqLeSelfPowLe
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hPowEqLeTrans_4 : T ^ 20 = T ^ 17 * T ^ 3 := by ring
  have hPowEqPowLePowLeft_7 : 100 ^ 17 ≤ T ^ 17 := pow_le_pow_left₀ (by norm_num) hT 17
  have hIndepGt : T ≤ G := le_trans (le_self_pow₀ coefficientNormInProof (by norm_num)) hG
  have hG0Impl : 0 < G := by linarith
  have hG1Impl : 1 ≤ G := by linarith
  have hPowEqBy_448 : 10 ^ 30 * T ^ 3 ≤ G := by
    have h1 : (10 : ℝ) ^ 30 ≤ 100 ^ 17 := by norm_num
    have h2 := mul_le_mul_of_nonneg_right (h1.trans hPowEqPowLePowLeft_7) (show (0 : ℝ) ≤ T ^ 3 by positivity)
    linarith only [h2, hPowEqLeTrans_4, hG]
  have hPowEqMulPow : (10 : ℝ) ^ 36 ≤ G := by
    have h1 : (100 : ℝ) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 10 ^ 30 by norm_num)
    have h3 : (10 : ℝ) ^ 30 * 100 ^ 3 = 10 ^ 36 := by norm_num
    linarith only [h2, h3, hPowEqBy_448]
  obtain ⟨y₀, hy₀, hApprox_2⟩ := J₀.approx _ hV
  have independentInProof_2 : H B₀ ≤ T ^ 2 := by
    rw [IsUniformLocal.H hB, ZMod.card]
    have h := mul_le_mul_of_nonneg_right coefficientNormInProof hT0Impl.le
    have e : T ^ 2 = T * T := by ring
    linarith only [differentiableOnEqExp, h, e, hT0Impl]
  have hValueNonneg : (0 : ℝ) < 1 / (10 * T) := by positivity
  have hδ1 : 1 / (10 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨s₀, hs₀, hBGtCoefficientNorm, -⟩ := isRatLePrimes w.bGt hB.1 (σ := T) (δ := 1 / (10 * T)) coefficientNormInProof hValueNonneg hδ1 independentInProof_2
  have hxw : (10 : ℝ) ^ 6 ≤ (G ^ 8) ^ 140 := by
    have h1 : (1 : ℝ) ≤ G ^ 8 := one_le_pow₀ hG1Impl
    calc (10 : ℝ) ^ 6 ≤ G := by linarith only [hPowEqMulPow]
      _ ≤ G ^ 8 := le_self_pow₀ hG1Impl (by norm_num)
      _ ≤ (G ^ 8) ^ 140 := le_self_pow₀ h1 (by norm_num)
  obtain ⟨ω, -, -, hΛ, -⟩ := mulIff_8 hxw
  have hLogBound_37 : Real.log (T / (1 / (10 * T))) ≤ 10 * T ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < T / (1 / (10 * T)) by positivity)
    have e : T / (1 / (10 * T)) = 10 * T ^ 2 := by field_simp
    rw [e] at h ⊢
    linarith
  have hLogEqLogNonneg_5 : 0 ≤ Real.log (T / (1 / (10 * T))) := by
    apply Real.log_nonneg
    rw [show T / (1 / (10 * T)) = 10 * T ^ 2 by field_simp]
    nlinarith
  obtain ⟨R₁, hR₁⟩ : ∃ R : ℝ, R = 20 * T * (1 + Real.log (T / (1 / (10 * T)))) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B : ℝ, B = 2000 * (T + 1) := ⟨_, rfl⟩
  rw [← hR₁, ← hB₁] at hs₀
  have hValueNonneg_120 : 0 ≤ R₁ := by rw [hR₁]; positivity
  have hByIdentity_304 : R₁ ≤ G := by
    have h1 : R₁ ≤ 20 * T * (1 + 10 * T ^ 2) := by
      rw [hR₁]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have coefficientNormMvPolynomial : T ≤ T ^ 3 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have e : 20 * T * (1 + 10 * T ^ 2) = 20 * T + 200 * T ^ 3 := by ring
    have h2 : 20 * T * (1 + 10 * T ^ 2) ≤ 10 ^ 30 * T ^ 3 := by
      rw [e]; linarith only [coefficientNormMvPolynomial, pow_pos hT0Impl 3]
    linarith only [h1, h2, hPowEqBy_448]
  have hBasicOpenBound : B₁ ≤ G := by
    have coefficientNormMvPolynomial : T ≤ T ^ 3 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have : 2000 * (T + 1) ≤ 10 ^ 30 * T ^ 3 := by linarith only [coefficientNormMvPolynomial, coefficientNormInProof]
    rw [hB₁]; linarith only [this, hPowEqBy_448]
  have hG2Impl : G ≤ G ^ 2 := le_self_pow₀ hG1Impl (by norm_num)
  have liftInProof_38 : 10 * G ≤ G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ G by linarith only [hPowEqMulPow]) hG0Impl.le
    have e : G * G = G ^ 2 := by ring
    linarith only [h, e]
  have hS2 : (100 : ℝ) ≤ G ^ 2 := by linarith only [liftInProof_38, hPowEqMulPow]
  have hPowIdentity_488 : 1 / G ^ 2 ≤ 1 / (10 * T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [liftInProof_38, hIndepGt])
  have finrankInProof_24 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    refine le_trans ?_ hΛ
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hG1Impl (by norm_num)
  obtain ⟨w₁, hw₁, hBGt_7, -⟩ := isRatLeDist w.bGt ω hS2 hPowIdentity_488 hδ1 hG2Impl (hByIdentity_304.trans hG2Impl) hG2Impl
    (hBasicOpenBound.trans hG2Impl) finrankInProof_24 hy₀ hs₀
  obtain ⟨R₂, hR₂⟩ : ∃ R : ℝ, R = G + R₁ + 1 / (10 * T) := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℝ, B = G + B₁ + 10 ^ 4 * (G + R₁ + 1) * Real.log (G ^ 2) := ⟨_, rfl⟩
  rw [← hR₂, ← hB₂] at hw₁
  have hTBound_4 : 1 / (10 * T) ≤ 1 := hδ1
  have hLogLeS_2 : Real.log G ≤ G := by linarith [Real.log_le_sub_one_of_pos hG0Impl]
  have hLogEqLogNonneg_23 : 0 ≤ Real.log G := Real.log_nonneg hG1Impl
  have hLeSelfPow_2 : G ≤ R₂ := by rw [hR₂]; linarith
  have hMulIdentity_277 : R₂ ≤ 3 * G := by rw [hR₂]; linarith
  have hPowEqBy_497 : B₂ ≤ G ^ 3 := by
    have hl : Real.log (G ^ 2) ≤ 2 * G := by rw [Real.log_pow]; push_cast; linarith
    have hAlgebraMapNeZero : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
    have h1 : 10 ^ 4 * (G + R₁ + 1) * Real.log (G ^ 2) ≤ 10 ^ 4 * (3 * G) * (2 * G) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hl hAlgebraMapNeZero (by positivity)
    have h2 : (10 : ℝ) ^ 36 * G ^ 2 ≤ G ^ 3 := by
      have : G ^ 3 = G * G ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hPowEqMulPow (by positivity)
    have h3 : 2 * G + 6 * 10 ^ 4 * G ^ 2 ≤ 10 ^ 36 * G ^ 2 := by
      linarith only [liftInProof_38, pow_pos hG0Impl 2]
    have e : 10 ^ 4 * (3 * G) * (2 * G) = 6 * 10 ^ 4 * G ^ 2 := by ring
    rw [hB₂]; linarith only [h1, h2, h3, e, hBasicOpenBound]
  have hLeSelfPow : 0 < R₂ := by linarith
  have hM0Impl : (0 : ℝ) < (40 * R₂ * T) ^ 2 := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(40 * R₂ * T) ^ 2⌉₊ := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hN]; exact Nat.ceil_pos.2 hM0Impl
  have hPowEqPowMul_12 : (40 * R₂ * T) ^ 2 ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
  have hPowEqBy_288 : (N : ℝ) ≤ 14401 * G ^ 4 := by
    have h1 : (N : ℝ) < (40 * R₂ * T) ^ 2 + 1 := by rw [hN]; exact Nat.ceil_lt_add_one hM0Impl.le
    have h2aImpl : 40 * R₂ * T ≤ 40 * (3 * G) * G :=
      mul_le_mul (mul_le_mul_of_nonneg_left hMulIdentity_277 (by norm_num)) hIndepGt hT0Impl.le (by positivity)
    have h2b : 40 * (3 * G) * G = 120 * G ^ 2 := by ring
    have h3 : (40 * R₂ * T) ^ 2 ≤ (120 * G ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h2aImpl.trans h2b.le) 2
    have h3bImpl : (120 * G ^ 2) ^ 2 = 14400 * G ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ G ^ 4 := one_le_pow₀ hG1Impl
    linarith
  have hMap_15 : G ^ 4 * G ^ 4 = G ^ 8 := by ring
  have hPowEqLeSelfPow_62 : (10 : ℝ) ^ 36 ≤ G ^ 4 := hPowEqMulPow.trans (le_self_pow₀ hG1Impl (by norm_num))
  have hPowEqLeSelfPow_55 : G ≤ G ^ 8 := le_self_pow₀ hG1Impl (by norm_num)
  have hPowEqPowLePowRight_197 : G ^ 2 ≤ G ^ 8 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have frameInProof_11 : (100 : ℝ) ≤ G ^ 8 := by linarith only [hPowEqLeSelfPow_55, hPowEqMulPow]
  have hPowIdentity_948 : 1 / G ^ 8 ≤ 1 / (10 * T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [liftInProof_38, hPowEqPowLePowRight_197, hIndepGt])
  have hPowIdentity_723 : R₂ ≤ G ^ 8 := by linarith only [hMulIdentity_277, liftInProof_38, hPowEqPowLePowRight_197, hG0Impl]
  have hPowEqBy_581 : B₂ ≤ G ^ 8 := by
    have : G ^ 3 ≤ G ^ 8 := pow_le_pow_right₀ hG1Impl (by norm_num)
    linarith
  have hNS : (N : ℝ) ≤ G ^ 8 := by
    have h := mul_le_mul_of_nonneg_right (show (14401 : ℝ) ≤ G ^ 4 by linarith only [hPowEqLeSelfPow_62])
      (show (0 : ℝ) ≤ G ^ 4 by positivity)
    linarith only [h, hMap_15, hPowEqBy_288]
  obtain ⟨w₂, hw₂, hBGtFrame, -⟩ := isRatLeSqrt_3 w.bGt ω frameInProof_11 hPowIdentity_948 hδ1 hPowIdentity_723 hPowEqBy_581 hX.1 hw₁ hNpos hNS
    (σ := 1) one_pos le_rfl hΛ
  refine ⟨w₂, hw₂.mono ?_ ?_, ?_⟩
  · have h1 : G ^ 2 ≤ G ^ 10 := pow_le_pow_right₀ hG1Impl (by norm_num)
    linarith only [h1, liftInProof_38, hG1Impl, hMulIdentity_277, hTBound_4]
  · have hLogEqLogNonneg_13 : Real.log (G ^ 8) ≤ 8 * G := by rw [Real.log_pow]; push_cast; linarith
    have hLogEqLogPow_4 : 0 ≤ Real.log (G ^ 8) := by rw [Real.log_pow]; positivity
    have hR1 : R₂ + 1 ≤ 4 * G := by linarith
    have hprodImpl : 4 * 10 ^ 5 * (N : ℝ) * (R₂ + 1) * Real.log (G ^ 8) ≤
        4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G)     * (8 * G) := by
      have h0 : (0 : ℝ) ≤ 4 * 10 ^ 5 * (N : ℝ)     := by positivity
      have hA : 4 * 10 ^ 5 * (N : ℝ) ≤ 4 * 10 ^    5 * (14401 * G ^ 4) := by linarith
      have hB : 4 * 10 ^ 5 * (N : ℝ) * (R₂ + 1)    ≤ 4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G) :=
        mul_le_mul hA hR1 (by linarith) (by positivity)
      exact mul_le_mul hB hLogEqLogNonneg_13 hLogEqLogPow_4 (by positivity)
    have hMap_14 : (4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G) * (8 * G) : ℝ) = 184332800000 * G ^ 6 := by ring
    have h10Impl : 10 ^ 12 * G ^ 6 ≤ G ^ 10 := by
      have e : G ^ 10 = G ^ 4 * G ^ 6 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans   (by norm_num) hPowEqLeSelfPow_62) (by positivity)
    have pointsInProof_13 : G ^ 3 ≤ G ^ 6 := pow_le_pow_right₀ hG1Impl (by norm_num)
    have h6Impl : (1 : ℝ) ≤ G ^ 6 := one_le_pow₀ hG1Impl
    linarith only [hprodImpl, hMap_14, h10Impl, pointsInProof_13, hPowEqBy_497, h6Impl]
  ·
    have hsq : 40 * R₂ * T ≤ Real.sqrt N := by
      rw [← Real.sqrt_sq (show 0 ≤ 40 * R₂ * T by positivity)]
      exact Real.sqrt_le_sqrt hPowEqPowMul_12
    have hq : 2 * R₂ / Real.sqrt N ≤ 1 / (20 * T) := by
      have hpos : 0 < 40 * R₂ * T := by positivity
      calc 2 * R₂ / Real.sqrt N ≤ 2 * R₂ / (40 * R₂ * T) :=
            div_le_div_of_nonneg_left (by positivity) hpos hsq
        _ = 1 / (20 * T) := by
            have : R₂ ≠ 0 := by positivity
            field_simp; ring
    have d2 : dist (projFixedByStabilizer X w₁) (projFixedByStabilizer X (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀)) ≤
        dist w₁ (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀) := MatrixTranslateIsSymmPhaseCases.distBound_34 X _ _
    have d3 := dist_triangle w₁ (y₀ ⊞₂ s₀) (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀)
    have mulLePow := RadialMetricAction.distBound y₀ s₀ (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X))) (entropyFiltration w.A.toGaussianGeometry B₀)
    have valuationIdentity_8 := dist_triangle w₂ (projFixedByStabilizer X w₁) (projFixedByStabilizer X (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀))
    have heImpl : s.e ≤ 1 / (100 * T) := by
      refine he.trans ?_
      rw [one_div]
      have h := mul_le_mul_of_nonneg_right hT hT0Impl.le
      have e : T ^ 2 = T * T := by ring
      exact inv_anti₀ (by positivity) (by linarith only [h, e])
    have hsum : 1 / (10 * T) + 1 / (20 * T) + (1 / (10 * T) + (1 / (100 * T) + 1 / (10 * T))) ≤ 1 / T := by
      have key : ∀ k : ℝ, 0 < k → 1 / (k * T) = (1 / T) / k := fun k hk => by field_simp
      rw [key 10 (by norm_num), key 20 (by norm_num), key 100 (by norm_num)]
      have ht := one_div_pos.2 hT0Impl
      linarith only [ht]
    linarith only [hBGtFrame, hq, d2, d3, mulLePow, valuationIdentity_8, hBGt_7, hApprox_2, hBGtCoefficientNorm, heImpl, hsum]

end ArtinLSeries.OneDivPosApproxTheory
