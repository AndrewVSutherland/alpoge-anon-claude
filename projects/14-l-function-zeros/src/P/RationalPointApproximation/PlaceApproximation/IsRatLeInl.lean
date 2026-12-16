module
public import P.RationalPointApproximation.PlaceApproximation.OneLePolynomialIff

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.CharZeroIsAlgClosedCondition_9

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

namespace LogSqrtHundredTheory

theorem logLeSqrt_9 {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w) ≤ 2 * Real.sqrt w := by
  have h1 : 0 < Real.sqrt (1 + w) := Real.sqrt_pos.mpr (by linarith)
  have h2 : Real.log (1 + w) = 2 * Real.log (Real.sqrt (1 + w)) := by
    rw [Real.log_sqrt (by linarith)]
    ring
  have h3 := Real.log_le_sub_one_of_pos h1
  have h4 : Real.sqrt (1 + w) ≤ 1 + Real.sqrt w := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hw, Real.sqrt_nonneg w]
  rw [h2]
  linarith

theorem logLeMul_37 {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w) ^ 2 ≤ 4 * w := by
  have h1 := logLeSqrt_9 hw
  have h0 : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 + w) ^ 2 ≤ (2 * Real.sqrt w) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (2 * Real.sqrt w) ^ 2 = 4 * w := by
    rw [mul_pow, Real.sq_sqrt hw]
    ring
  linarith

theorem sqrtBound_3 {C₀ algebraMapInProof R Bp Λ b : ℝ} (hC₀ : 0 < C₀) (hOneLeC_2 : 1 ≤ algebraMapInProof) (hR : 1 ≤ R) (hValueNonneg_109 : 0 ≤ Bp)
    (hValueNonneg_23 : 0 ≤ Λ) (ha1Impl : 1 ≤ Bp + 1 + Λ)
    (hb : b ≤ 2 * algebraMapInProof * (Bp + R * Λ + 1 + 2 * C₀ * algebraMapInProof * R * Λ ^ 2) + (R + 8 * C₀ * algebraMapInProof * R)) :
    b ≤ (12 * C₀ + 7) * algebraMapInProof ^ 2 * R * (Bp + 1 + Λ) ^ 2 := by
  set a := Bp + 1 + Λ with ha
  have hOneLePow : Bp ≤ a := by linarith only [ha, hValueNonneg_23]
  have hAnalyticAtEqBy : Λ ≤ a := by linarith only [ha, hValueNonneg_109]
  have hR0Impl : 0 ≤ R := by linarith only [hR]
  have hAlgebraMapNonneg : 0 ≤ algebraMapInProof := by linarith only [hOneLeC_2]
  have ha0 : 0 ≤ a := by linarith only [ha1Impl]
  set q := algebraMapInProof ^ 2 * R * a ^ 2 with hq
  have hA : a ≤ a ^ 2 := by nlinarith only [ha1Impl]
  have hcc : algebraMapInProof ≤ algebraMapInProof ^ 2 := by nlinarith only [hOneLeC_2]
  have hm : algebraMapInProof * a ≤ algebraMapInProof ^ 2 * a ^ 2 := mul_le_mul hcc hA ha0 (sq_nonneg algebraMapInProof)
  have hMulLeM : algebraMapInProof ^ 2 * a ^ 2 ≤ q := by
    have e : q = (algebraMapInProof ^ 2 * a ^ 2) * R := by rw [hq]; ring
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hR
  have hca : algebraMapInProof * a ≤ q := hm.trans hMulLeM
  have hAlgebraMapEqBy_71 : algebraMapInProof * R * a ≤ q := by
    have e1 : algebraMapInProof * R * a = R * (algebraMapInProof * a) := by ring
    have e2 : q = R * (algebraMapInProof ^ 2 * a ^ 2) := by rw [hq]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hm hR0Impl
  have t1 : algebraMapInProof * Bp ≤ q := (mul_le_mul_of_nonneg_left hOneLePow hAlgebraMapNonneg).trans hca
  have t2 : algebraMapInProof * R * Λ ≤ q := (mul_le_mul_of_nonneg_left hAnalyticAtEqBy (mul_nonneg hAlgebraMapNonneg hR0Impl)).trans hAlgebraMapEqBy_71
  have t3Impl : algebraMapInProof ≤ q := (le_mul_of_one_le_right hAlgebraMapNonneg ha1Impl).trans hca
  have univPiFinset : algebraMapInProof ^ 2 * R * Λ ^ 2 ≤ q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hValueNonneg_23 hAnalyticAtEqBy 2) (mul_nonneg (sq_nonneg _) hR0Impl)
  have powBoundInProof_10 : algebraMapInProof * R ≤ q := (le_mul_of_one_le_right (mul_nonneg hAlgebraMapNonneg hR0Impl) ha1Impl).trans hAlgebraMapEqBy_71
  have ltOfLeOfNeSubAddCancel : R ≤ q := (le_mul_of_one_le_left hR0Impl hOneLeC_2).trans powBoundInProof_10
  have arithmeticActionLeSubalgebra := mul_le_mul_of_nonneg_left univPiFinset hC₀.le
  have hMulLeMulOfNonnegLeftIdentity_65 := mul_le_mul_of_nonneg_left powBoundInProof_10 hC₀.le
  have e : 2 * algebraMapInProof * (Bp + R * Λ + 1 + 2 * C₀ * algebraMapInProof * R * Λ ^ 2) + (R + 8 * C₀ * algebraMapInProof * R) =
      2 * (algebraMapInProof * Bp) + 2 * (algebraMapInProof * R * Λ) + 2 * algebraMapInProof + 4 * (C₀ * (algebraMapInProof ^ 2 * R * Λ ^ 2)) + R +
        8 * (C₀ * (algebraMapInProof * R)) := by ring
  have e' : (12 * C₀ + 7) * algebraMapInProof ^ 2 * R * a ^ 2 = 12 * (C₀ * q) + 7 * q := by rw [hq]; ring
  rw [e']
  rw [e] at hb
  linarith only [hb, t1, t2, t3Impl, arithmeticActionLeSubalgebra, ltOfLeOfNeSubAddCancel, hMulLeMulOfNonnegLeftIdentity_65]

end LogSqrtHundredTheory

open LogSqrtHundredTheory in
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] in
theorem isRatLeInl : ∃ C : ℝ, 1 ≤ C ∧ ∀ (h : SubmoduleMaskElimMaskData L) (algebraMapInProof : ℝ) (m0 : ℕ), ModelCondition h algebraMapInProof m0 →
    ∀ (p : valuationSubringInProof L) (s : MvPolynomialSmallAevalIsLeftData h p) (x : h.W.M.F) (R B matrixInProof_25 δ : ℝ), 1 ≤ R → 0 < δ → δ ≤ 1 →
      s.lengthInProof ≤ matrixInProof_25 → h.IsRat x R (B + R * Real.log (2 * R * (1 + h.logCard p * matrixInProof_25) / δ)) →
      radius (polynomialIff x) * (1 + h.logCard p * matrixInProof_25) ≤ δ →
      (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ x) s.mvPolynomialEqAeval ≤
        C * algebraMapInProof ^ 2 * R * (max B 0 + 1 + Real.log (2 * R * (1 + matrixInProof_25) / δ)) ^ 2 := by
  obtain ⟨C₀, hC₀, H⟩ := oneLePolynomialIff (L := L)
  refine ⟨12 * C₀ + 7, by linarith only [hC₀], ?_⟩
  intro h algebraMapInProof m0 hL p s x R B matrixInProof_25 δ hR hδ hδ1 hlen hx sqrtLog_7
  set w := h.logCard p with algebraMapInProof_188
  have hAlgebraMapLeT : 100 ≤ algebraMapInProof := hL.hundred
  have hAlgebraMapNonneg : 0 ≤ algebraMapInProof := by linarith only [hAlgebraMapLeT]
  have hR0Impl : 0 ≤ R := by linarith only [hR]
  have hd1Impl : (1 : ℝ) ≤ Fintype.card h.D :=
    Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr h.b.index_nonempty)
  have hdc : (Fintype.card h.D : ℝ) ≤ algebraMapInProof := hL.finrankPos
  have hP2 : (2 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.two_le
  have hLogLeS : Real.log 2 ≤ Real.log (p.1.P : ℕ) := Real.log_le_log (by norm_num) hP2
  have hLogIdentity_3 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [this]
  have hWLeD : w = Real.log (p.1.P : ℕ) / Fintype.card h.D := rfl
  have hd0Impl : (0 : ℝ) < Fintype.card h.D := by linarith only [hd1Impl]
  have hw0 : 0 < w := by
    rw [hWLeD]
    exact div_pos (by linarith only [hLogIdentity_3, hLogLeS]) hd0Impl
  have hwc : 1 ≤ 2 * algebraMapInProof * w := by
    rw [hWLeD, mul_div_assoc', le_div_iff₀ hd0Impl]
    have := mul_le_mul_of_nonneg_left (le_of_lt (hLogIdentity_3.trans_le hLogLeS)) hAlgebraMapNonneg
    linarith only [this, hdc]
  have hlen0 : 0 ≤ s.lengthInProof := s.expNonneg
  have hMatrixEqLeTrans_2 : 0 ≤ matrixInProof_25 := le_trans hlen0 hlen
  have hMatrixEqMulNonneg : 0 ≤ w * matrixInProof_25 := mul_nonneg hw0.le hMatrixEqLeTrans_2
  have hMulEqMulNonneg_66 : 0 ≤ w * s.lengthInProof := mul_nonneg hw0.le hlen0
  have hwl : w * s.lengthInProof ≤ w * matrixInProof_25 := mul_le_mul_of_nonneg_left hlen hw0.le
  have hLamEqAbsLeOfSqLeSq : radius (polynomialIff x) * (1 + w * s.lengthInProof) ≤ 1 := by
    have hn0Impl : 0 ≤ radius (polynomialIff x) := valueNonneg _
    have h2 : radius (polynomialIff x) * (1 + w * s.lengthInProof) ≤ radius (polynomialIff x) * (1 + w * matrixInProof_25) :=
      mul_le_mul_of_nonneg_left (by linarith only [hwl]) hn0Impl
    linarith only [h2, sqrtLog_7, hδ1]
  have key := H h algebraMapInProof m0 hL p s x R _ hx hR hLamEqAbsLeOfSqLeSq
  set Λ := Real.log (2 * R * (1 + matrixInProof_25) / δ) with mixedEmbeddingInProof_2
  set ℓ := Real.log (1 + w) with logInProof_199
  set l1 := Real.log (2 * R * (1 + w * matrixInProof_25) / δ) with logMatrix_2
  set l2Impl := Real.log (2 * R * (1 + w * s.lengthInProof)) with logInProof_194
  have hMatrixEqLeMulOfOneLeRight : R ≤ R * (1 + matrixInProof_25) := le_mul_of_one_le_right hR0Impl (by linarith only [hMatrixEqLeTrans_2])
  have hMatrixEqBy_49 : 2 ≤ 2 * R * (1 + matrixInProof_25) / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith only [hMatrixEqLeMulOfOneLeRight, hδ1, hR]
  have hValueNonneg_23 : 0 ≤ Λ := Real.log_nonneg (by linarith only [hMatrixEqBy_49])
  have hValueNonneg_25 : 0 ≤ ℓ := Real.log_nonneg (by linarith only [hw0])
  have hByIdentity_502 : ℓ ≤ w := by
    have := Real.log_le_sub_one_of_pos (by linarith only [hw0] : (0 : ℝ) < 1 + w)
    linarith only [this]
  have hLe_53 : ℓ ^ 2 ≤ 4 * w := logLeMul_37 hw0.le
  have hNormEqLtOfLeOfLt_3 : 0 < 2 * R * (1 + w * matrixInProof_25) := by nlinarith only [hMatrixEqMulNonneg, hR]
  have hl1Impl : l1 ≤ Λ + ℓ := by
    rw [logMatrix_2, mixedEmbeddingInProof_2, logInProof_199, ← Real.log_mul (by linarith only [hMatrixEqBy_49]) (by linarith only [hw0])]
    apply Real.log_le_log (div_pos hNormEqLtOfLeOfLt_3 hδ)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
    have : 0 ≤ 2 * R * (w + matrixInProof_25) := mul_nonneg (by linarith only [hR]) (by linarith only [hw0, hMatrixEqLeTrans_2])
    nlinarith only [this]
  have hEquivPermEqPow_3 : 1 ≤ 2 * R * (1 + w * s.lengthInProof) := by
    have : 0 ≤ R * (w * s.lengthInProof) := mul_nonneg hR0Impl hMulEqMulNonneg_66
    nlinarith only [this, hR]
  have hLogEqLogNonneg_6 : 0 ≤ l2Impl := Real.log_nonneg hEquivPermEqPow_3
  have hLogIdentity_110 : l2Impl ≤ l1 := by
    apply Real.log_le_log (by linarith only [hEquivPermEqPow_3])
    rw [le_div_iff₀ hδ]
    have h3 := mul_le_mul_of_nonneg_left hwl (by linarith only [hR] : (0 : ℝ) ≤ 2 * R)
    have h4 : 0 ≤ 2 * R * (1 + w * s.lengthInProof) * (1 - δ) :=
      mul_nonneg (by linarith only [hEquivPermEqPow_3]) (by linarith only [hδ1])
    nlinarith only [h3, h4]
  have hPowEqBy_473 : l2Impl ^ 2 ≤ 2 * Λ ^ 2 + 8 * w := by
    have h1 : l2Impl ^ 2 ≤ (Λ + ℓ) ^ 2 := pow_le_pow_left₀ hLogEqLogNonneg_6 (hLogIdentity_110.trans hl1Impl) 2
    nlinarith only [h1, sq_nonneg (Λ - ℓ), hLe_53]
  have hBLtP : B ≤ max B 0 := le_max_left _ _
  have hValueNonneg_109 : 0 ≤ max B 0 := le_max_right _ _
  set b := (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ x) s.mvPolynomialEqAeval with hcposInProof_3
  have hAlgebraMapEqMulNonneg_5 : 0 ≤ C₀ * algebraMapInProof * R := mul_nonneg (mul_nonneg hC₀.le hAlgebraMapNonneg) hR0Impl
  have hY0Impl : 0 ≤ max B 0 + R * Λ + 1 + 2 * C₀ * algebraMapInProof * R * Λ ^ 2 := by
    have h1 : 0 ≤ R * Λ := mul_nonneg hR0Impl hValueNonneg_23
    have h2 : 0 ≤ C₀ * algebraMapInProof * R * Λ ^ 2 := mul_nonneg hAlgebraMapEqMulNonneg_5 (sq_nonneg _)
    linarith only [h1, h2, hValueNonneg_109]
  have hwb : w * b ≤ (max B 0 + R * Λ + 1 + 2 * C₀ * algebraMapInProof * R * Λ ^ 2) + w * (R + 8 * C₀ * algebraMapInProof * R) := by
    have e1 : R * l1 ≤ R * Λ + R * w := by
      have h1 : l1 ≤ Λ + w := by linarith only [hl1Impl, hByIdentity_502]
      have h2 := mul_le_mul_of_nonneg_left h1 hR0Impl
      linarith only [h2, mul_add R Λ w]
    have e2 : C₀ * algebraMapInProof * R * l2Impl ^ 2 ≤ C₀ * algebraMapInProof * R * (2 * Λ ^ 2 + 8 * w) :=
      mul_le_mul_of_nonneg_left hPowEqBy_473 hAlgebraMapEqMulNonneg_5
    nlinarith only [key, e1, e2, hBLtP]
  have hbdImpl : b ≤ 2 * algebraMapInProof * (max B 0 + R * Λ + 1 + 2 * C₀ * algebraMapInProof * R * Λ ^ 2) + (R + 8 * C₀ * algebraMapInProof * R) := by
    have h1 := le_mul_of_one_le_left hY0Impl hwc
    have h2 : w * b ≤ w * (2 * algebraMapInProof * (max B 0 + R * Λ + 1 + 2 * C₀ * algebraMapInProof * R * Λ ^ 2) +
        (R + 8 * C₀ * algebraMapInProof * R)) := by nlinarith only [hwb, h1]
    exact le_of_mul_le_mul_left h2 hw0
  have hOneLeC_2 : 1 ≤ algebraMapInProof := by linarith only [hAlgebraMapLeT]
  have ha1Impl : 1 ≤ max B 0 + 1 + Λ := by linarith only [hValueNonneg_109, hValueNonneg_23]
  exact sqrtBound_3 hC₀ hOneLeC_2 hR hValueNonneg_109 hValueNonneg_23 ha1Impl hbdImpl

end ArtinLSeries.PlaceApproximation.CharZeroIsAlgClosedCondition_9
