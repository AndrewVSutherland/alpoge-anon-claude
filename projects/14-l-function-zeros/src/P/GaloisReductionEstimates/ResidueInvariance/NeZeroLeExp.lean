module
public import P.GaloisReductionEstimates.ResidueInvariance.HyyHyCur

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ZpowNonnegLoLeTheory

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p}


set_option maxHeartbeats 800000 in
theorem matrixBound_270 (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S)
    (hb : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)) :
    conePairing Q.submonoidEndRes_2 Q.submonoidEndHaveIPrime_2 ≤ conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity Q.u') +
      1000 * Q.subringInProof_16 ^ (1000 : ℝ) * (Q.realInProof_3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hInvPosIdentity : 0 < sc.T⁻¹ := inv_pos.mpr hT0Impl
  have hMulInvCancelIdentity : sc.T⁻¹ ≤ 1 := by nlinarith [mul_inv_cancel₀ hT0Impl.ne']
  have hderivPowAt : sc.T ^ (-8 : ℤ) ≤ sc.T⁻¹ := powBoundInProof_705 coefficientNormInProof (by norm_num)
  have hPowEqZpowNonneg : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg hT0Impl.le _
  have hZ1 := Q.hOneLeSubring
  have hZ0 : (0 : ℝ) < Q.subringInProof_16 := by linarith
  have hAddBound_15 : 1 ≤ g.β := oneBound_183 Q.D
  have filterInProof_54 : (0 : ℝ) < g.β := by linarith
  have hCardEqBy_30 : ∀ k : ℕ, k ≤ 1000 → Q.subringInProof_16 ^ k ≤ Q.subringInProof_16 ^ (1000 : ℝ) := fun k hk => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hZ1 (by exact_mod_cast hk)
  have hSubringEqRpowNonneg : (0 : ℝ) ≤ Q.subringInProof_16 ^ (1000 : ℝ) := Real.rpow_nonneg hZ0.le _
  have hZ2 : Q.subringInProof_16 ≤ Q.subringInProof_16 ^ 2 := by nlinarith
  have hSubringEqMulLeMulOfNonnegLeft : Q.subringInProof_16 ^ 2 ≤ Q.subringInProof_16 ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hZ2 hZ0.le]
  have hSubringEqMulLeMulOfNonnegLeft_2 : Q.subringInProof_16 ^ 3 ≤ Q.subringInProof_16 ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hSubringEqMulLeMulOfNonnegLeft hZ0.le]
  obtain ⟨hy2, -, hu2⟩ := Q.filterLeB
  have hMap_2 := Q.powIdentity_12.1
  have hy0 := valueNonneg (S.polynomialIdentity (Q.xs Q.D.c₀))
  have hu0 := valueNonneg (S.polynomialIdentity Q.u')
  have hF0 := valueNonneg (S.repEqZero Q.D.divisorsImage.X)
  have hyZ : radius (S.polynomialIdentity (Q.xs Q.D.c₀)) ≤ Q.subringInProof_16 := xLeY_11 hy0 hZ0.le (by linarith)
  have hCocompact : radius (S.polynomialIdentity Q.u') ≤ Q.subringInProof_16 := xLeY_11 hu0 hZ0.le (by linarith)
  have logHeightInProof_10 : radius (S.repEqZero Q.D.divisorsImage.X) ≤ Q.subringInProof_16 := xLeY_11 hF0 hZ0.le (by linarith)
  have hh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [Q.D.hValueEqZero, h0, add_zero, Real.log_one]; positivity
  obtain ⟨V₀, locInl, hpr, hx⟩ := Q.toExtInProof_3 Q.D.c₀
  have coreInProof_98 := Q.D.powLeRes (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh V₀ locInl hpr _ hx
  have hLe_52 := Q.E.powLeRes_2 Q.u' Q.toExtInProof_5
  have hyT : (radius (S.polynomialIdentity (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) ≤ 2 * Q.subringInProof_16 * sc.T⁻¹ :=
    mul_le_mul (by linarith) hderivPowAt hPowEqZpowNonneg (by linarith)
  have logNumberField_3 : (radius (S.polynomialIdentity Q.u') + 1) * sc.T ^ (-8 : ℤ) ≤ 2 * Q.subringInProof_16 * sc.T⁻¹ :=
    mul_le_mul (by linarith) hderivPowAt hPowEqZpowNonneg (by linarith)
  have updateInProof_20 := mul_le_mul_of_nonneg_left hMulInvCancelIdentity (by linarith : (0 : ℝ) ≤ 2 * Q.subringInProof_16)
  have hSubringEqBy_6 : radius Q.submonoidEndRes_2 ≤ 2 * Q.subringInProof_16 := by
    rw [(Q.matrixIdentity_260 (S.polynomialIdentity Q.u')).1]
    exact xLeY_11 (valueNonneg _) (by linarith) (by nlinarith)
  have hSubringEqBy_19 : radius Q.submonoidEndHaveIPrime_2 ≤ 2 * Q.subringInProof_16 := by
    rw [(Q.matrixIdentity_260 (S.polynomialIdentity Q.u')).2.1]
    exact xLeY_11 (valueNonneg _) (by linarith) (by nlinarith)
  rcases le_or_gt 1 (Q.realInProof_3 + sc.T⁻¹) with hδ | hδ
  · have hc1 := BinaryForms.submonoidEnd.matrixBound_5 Q.submonoidEndRes_2 Q.submonoidEndHaveIPrime_2 OnePoint.infty
    have hc2Impl := (abs_le.mp (matrixLeMul (Q.submonoidEndRes_2.ringHomBound OnePoint.infty) (Q.submonoidEndHaveIPrime_2.ringHomBound OnePoint.infty))).2
    rw [BinaryForms.submonoidEnd.matrixIdentityMatrixEq, BinaryForms.submonoidEnd.matrixIdentityMatrixEq] at hc2Impl
    have hc3 := mul_le_mul hSubringEqBy_6 hSubringEqBy_19 (valueNonneg _) (by linarith)
    have hc4Impl := (abs_le.mp (matrixLeMul (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity Q.u'))).1
    have complexInProof_9 := mul_le_mul hyZ hCocompact hu0 hZ0.le
    have hc6Impl : (1 : ℝ) ≤ (Q.realInProof_3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hδ (by norm_num)
    have hc7 := mul_le_mul_of_nonneg_left hc6Impl (mul_nonneg (by norm_num) hSubringEqRpowNonneg : (0 : ℝ) ≤ 1000 * Q.subringInProof_16 ^ (1000 : ℝ))
    have hPowEqOne_4 := hCardEqBy_30 2 (by norm_num)
    linarith
  obtain ⟨δ, hMulEqLeMulOfOneLeRight⟩ : ∃ d : ℝ, d = Q.realInProof_3 + sc.T⁻¹ := ⟨_, rfl⟩
  rw [← hMulEqLeMulOfOneLeRight] at hδ ⊢
  have hValuePos_26 := Q.hRealNonneg
  have hValueNonneg : 0 < δ := by rw [hMulEqLeMulOfOneLeRight]; linarith
  have idealInProof_70 : Q.realInProof_3 ≤ δ := by rw [hMulEqLeMulOfOneLeRight]; linarith
  have hPowEqFieldSimp_2 : sc.T⁻¹ ≤ δ := by rw [hMulEqLeMulOfOneLeRight]; linarith
  obtain ⟨r, hrd⟩ : ∃ x : ℝ, x = √δ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact Real.sqrt_nonneg _
  have hr2Impl : r ^ 2 = δ := by rw [hrd]; exact Real.sq_sqrt hValueNonneg.le
  have hr1 : r ≤ 1 := by nlinarith only [hr2Impl, hδ, hr0]
  have hδr : δ ≤ r := by nlinarith only [hr2Impl, hr1, hr0]
  have hBaseIdentity_7 : r ≤ δ ^ ((1 : ℝ) / 8) := by
    rw [hrd, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hValueNonneg hδ.le (by norm_num)
  have hValueNonneg_21 : 0 < g.η := g.hValuePos_2
  obtain ⟨e, hed⟩ : ∃ x : ℝ, x = Real.exp (-g.η) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [hed]; exact Real.exp_pos _
  have he1 : e ≤ 1 := by
    rw [hed]; have h := Real.exp_le_exp.mpr (show -g.η ≤ 0 by linarith); rwa [Real.exp_zero] at h
  have hSingleIdentityDivisibility : e * (1 + g.η) ≤ 1 := by
    rw [hed]
    calc Real.exp (-g.η) * (1 + g.η) ≤ Real.exp (-g.η) * Real.exp g.η :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp g.η]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hSubringBound_2 : 1 ≤ g.η * Q.subringInProof_16 := by
    have h := mul_le_mul_of_nonneg_left Q.hSubringBound hValueNonneg_21.le
    rwa [mul_inv_cancel₀ hValueNonneg_21.ne'] at h
  have isUnitInProof_123 : g.η ≤ 2 * (1 - e) := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - e) (by linarith [Q.arithmeticPos] : (0 : ℝ) ≤ 1 - g.η)]
  have hlam : 1 ≤ 2 * Q.subringInProof_16 * (1 - e) := by linarith [mul_le_mul_of_nonneg_left isUnitInProof_123 hZ0.le]
  have hLamNonneg_2 : 0 < 1 - e := by nlinarith only [hlam, hZ0]
  obtain ⟨PbImpl, coeffTwo_2⟩ : ∃ x : ℝ, x = ((p.1.P : ℕ) : ℝ) ^ Q.b := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hOneLePowIdentity_7 : 1 ≤ PbImpl := by rw [coeffTwo_2]; exact one_le_pow₀ hP1
  have hPowLeIdentity := Q.pow_le.2
  have hValueNonneg_110 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := by positivity
  obtain ⟨M, hMdImpl⟩ : ∃ x : ℝ, x = PbImpl * g.β := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hMdImpl]; exact one_le_mul_of_one_le_of_one_le hOneLePowIdentity_7 hAddBound_15
  have hM0Impl : 0 ≤ M := by linarith
  have hIntermediateFieldIdentity_8 : g.β ≤ M := by rw [hMdImpl]; exact le_mul_of_one_le_left filterInProof_54.le hOneLePowIdentity_7
  have hValuationEqValuationUnit : expInProof_91 Q = (1 - e) * M := by unfold expInProof_91; rw [← hed, ← coeffTwo_2, hMdImpl]
  have hsvImpl : mvPolynomialInProof_9 Q = e * (PbImpl * Q.D.lo) := by unfold mvPolynomialInProof_9; rw [← hed, ← coeffTwo_2]
  have hDivPosIdentity_2 : 0 < expInProof_91 Q := by rw [hValuationEqValuationUnit]; exact mul_pos hLamNonneg_2 (by linarith)
  have hMulLeOfLeOneLeftIdentity : expInProof_91 Q ≤ M := by rw [hValuationEqValuationUnit]; exact mul_le_of_le_one_left hM0Impl (by linarith)
  have hSubringEqMulLeMulOfNonnegRight : M ≤ 2 * Q.subringInProof_16 * expInProof_91 Q := by rw [hValuationEqValuationUnit]; linarith [mul_le_mul_of_nonneg_right hlam hM0Impl]
  have hLoLeHi_2 : Q.D.lo ≤ g.β * Q.subringInProof_16 := Q.D.lo_le.trans Q.lamBound_5.1
  have hLoNonneg_2 : 0 < Q.D.lo := by linarith [Q.D.mulBoundInProof_2]
  have hMvPolynomialEqMulNonneg_2 : 0 ≤ mvPolynomialInProof_9 Q := by rw [hsvImpl]; exact mul_nonneg he0.le (mul_nonneg (by linarith) hLoNonneg_2.le)
  have hMvPolynomialEqBy_24 : mvPolynomialInProof_9 Q ≤ M * Q.subringInProof_16 := by
    rw [hsvImpl]
    have a := mul_le_mul_of_nonneg_left hLoLeHi_2 (by linarith : (0 : ℝ) ≤ PbImpl)
    have b : 0 ≤ PbImpl * Q.D.lo := mul_nonneg (by linarith) hLoNonneg_2.le
    have c := mul_le_of_le_one_left b he1
    rw [hMdImpl]; linarith
  have hMvPolynomialIdentity_99 : mvPolynomialInProof_9 Q ≤ M * Q.subringInProof_16 ^ 3 :=
    hMvPolynomialEqBy_24.trans (mul_le_mul_of_nonneg_left (hZ2.trans hSubringEqMulLeMulOfNonnegLeft) hM0Impl)
  have hPowEqLeTrans_4 : sc.T ^ (-20 : ℤ) ≤ δ := (powBoundInProof_705 coefficientNormInProof (by norm_num)).trans hPowEqFieldSimp_2
  have hPowLeT_3 : sc.T ^ (-9 : ℤ) ≤ δ := (powBoundInProof_705 coefficientNormInProof (by norm_num)).trans hPowEqFieldSimp_2
  have hPowEqZpowNonneg_2 : (0 : ℝ) ≤ sc.T ^ (-20 : ℤ) := zpow_nonneg hT0Impl.le _
  have hPowEqZpowNonneg_3 : (0 : ℝ) ≤ sc.T ^ (-9 : ℤ) := zpow_nonneg hT0Impl.le _
  have hIsOpenEqIsOpenBall : Q.D.o ≤ 20 * g.β * δ := by
    unfold NeZeroAlgebraicNumbersCurData.o; exact mul_le_mul_of_nonneg_left hPowEqLeTrans_4 (by linarith)
  have hPowIdentity_19 : Q.E.o ≤ 20 * g.β * δ := by
    unfold NeZeroAlgebraicNumbersCurData.o; exact mul_le_mul_of_nonneg_left hPowEqLeTrans_4 (by linarith)
  have hUnfoldIdentity_14 : 0 ≤ Q.D.o := by unfold NeZeroAlgebraicNumbersCurData.o; exact mul_nonneg (by linarith) hPowEqZpowNonneg_2
  have hUnfoldIdentity_11 : 0 ≤ Q.E.o := by unfold NeZeroAlgebraicNumbersCurData.o; exact mul_nonneg (by linarith) hPowEqZpowNonneg_2
  have hCurEqBy_2 : Q.D.curInProof ≤ 4 * δ := by
    unfold NeZeroAlgebraicNumbersCurData.curInProof; exact mul_le_mul_of_nonneg_left hPowLeT_3 (by norm_num)
  have hCurEqBy : Q.E.curInProof ≤ 4 * δ := by
    unfold NeZeroAlgebraicNumbersCurData.curInProof; exact mul_le_mul_of_nonneg_left hPowLeT_3 (by norm_num)
  have hUnfoldIdentity_28 : 0 ≤ Q.D.curInProof := by unfold NeZeroAlgebraicNumbersCurData.curInProof; exact mul_nonneg (by norm_num) hPowEqZpowNonneg_3
  have hPrimrecSuccIdentity : polynomialIdentity_93 Q ≤ 2 * Q.subringInProof_16 * δ := by
    unfold polynomialIdentity_93; exact hyT.trans (mul_le_mul_of_nonneg_left hPowEqFieldSimp_2 (by linarith))
  have hPolynomialIdentityEqBy_3 : polynomialIdentity_55 Q ≤ 23 * M * Q.subringInProof_16 * δ := by
    unfold polynomialIdentity_55
    rw [← coeffTwo_2]
    have hX : Q.D.o + Q.D.lo * Q.realInProof_3 + g.β * (radius (S.polynomialIdentity (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) ≤
        23 * g.β * Q.subringInProof_16 * δ := by
      have a := mul_le_mul hLoLeHi_2 idealInProof_70 hValuePos_26 (mul_nonneg filterInProof_54.le hZ0.le)
      have b : g.β * ((radius (S.polynomialIdentity (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) ≤ g.β * (2 * Q.subringInProof_16 * δ) :=
        mul_le_mul_of_nonneg_left (hyT.trans (mul_le_mul_of_nonneg_left hPowEqFieldSimp_2 (by linarith))) filterInProof_54.le
      have c := mul_le_mul_of_nonneg_left hZ1 (by positivity : (0 : ℝ) ≤ 20 * g.β * δ)
      linarith
    have := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ PbImpl)
    rw [hMdImpl]; linarith
  have subringIdentity_58 : polynomialIdentityMvPolynomial Q ≤ 27 * M * Q.subringInProof_16 ^ 2 * δ := by
    unfold polynomialIdentityMvPolynomial
    have a := mul_le_mul hMvPolynomialEqBy_24 logHeightInProof_10 hF0 (mul_nonneg hM0Impl hZ0.le)
    have b := mul_le_mul a hCurEqBy_2 hUnfoldIdentity_28 (mul_nonneg (mul_nonneg hM0Impl hZ0.le) hZ0.le)
    have c := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ 23 * M * δ)
    linarith
  have hPrimrecSuccIdentity_2 : hyyHyCur Q ≤ 6 * Q.subringInProof_16 * r := by
    unfold hyyHyCur
    have isCoprimeAlgebraMap_2 := Q.E.divisorsImage.hMatrixBound_3
    have hMatrixNonneg_3 : 0 < Q.E.divisorsImage.matrixInProof_19 := by linarith
    have hLoLeIdentity_2 : 0 ≤ Q.E.hi := by linarith [Q.E.mulBoundInProof_2, Q.E.lo_le]
    have hClosedBallMembership : 0 ≤ Q.E.hi * Q.realInProof_3 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ) :=
      add_nonneg (mul_nonneg hLoLeIdentity_2 hValuePos_26) (mul_nonneg (mul_nonneg filterInProof_54.le (sq_nonneg _)) hPowEqZpowNonneg)
    have eqnsInProof_3 : Q.E.hi * Q.realInProof_3 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ) ≤ 2 * g.β * Q.subringInProof_16 ^ 2 * δ := by
      have a := mul_le_mul Q.lamBound_5.2 idealInProof_70 hValuePos_26 (mul_nonneg filterInProof_54.le hZ0.le)
      have b := mul_le_mul_of_nonneg_left (powBoundInProof_902 coefficientNormInProof) filterInProof_54.le
      have b2Impl := mul_le_mul_of_nonneg_left hPowEqFieldSimp_2 filterInProof_54.le
      have c := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ g.β * δ)
      have d := mul_le_mul_of_nonneg_left (hZ1.trans hZ2) (by positivity : (0 : ℝ) ≤ g.β * δ)
      linarith
    have hHyyHyBound : 2 * Q.E.hyyHy Q.realInProof_3 / (Q.E.cur.k : ℝ) ≤
        2 * Q.E.divisorsImage.matrixInProof_19 * (Q.E.hi * Q.realInProof_3 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ)) := by
      unfold NeZeroAlgebraicNumbersCurData.hyyHy
      rcases eq_or_ne (Q.E.cur.k : ℝ) 0 with hk | hk
      · rw [hk, div_zero]; exact mul_nonneg (by linarith) hClosedBallMembership
      · exact le_of_eq (by rw [div_eq_iff hk]; ring)
    have hinImpl : 2 * Q.E.divisorsImage.matrixInProof_19 * (Q.E.hi * Q.realInProof_3 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ)) ≤
        (2 * Q.subringInProof_16 * r * Q.E.divisorsImage.matrixInProof_19) ^ 2 := by
      have a := mul_le_mul_of_nonneg_left eqnsInProof_3 (by linarith : (0 : ℝ) ≤ 2 * Q.E.divisorsImage.matrixInProof_19)
      have b := mul_le_mul_of_nonneg_left isCoprimeAlgebraMap_2 (by positivity : (0 : ℝ) ≤ 4 * Q.E.divisorsImage.matrixInProof_19 * Q.subringInProof_16 ^ 2 * δ)
      have e : (2 * Q.subringInProof_16 * r * Q.E.divisorsImage.matrixInProof_19) ^ 2 = 4 * Q.E.divisorsImage.matrixInProof_19 * Q.subringInProof_16 ^ 2 * δ * Q.E.divisorsImage.matrixInProof_19 := by
        rw [← hr2Impl]; ring
      linarith
    have hsq : √(2 * Q.E.hyyHy Q.realInProof_3 / (Q.E.cur.k : ℝ)) ≤ 2 * Q.subringInProof_16 * r * Q.E.divisorsImage.matrixInProof_19 :=
      (Real.sqrt_le_sqrt (hHyyHyBound.trans hinImpl)).trans_eq
        (Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hZ0.le) hr0) hMatrixNonneg_3.le))
    have hdivImpl : √(2 * Q.E.hyyHy Q.realInProof_3 / (Q.E.cur.k : ℝ)) / Q.E.divisorsImage.matrixInProof_19 ≤ 2 * Q.subringInProof_16 * r := by
      rw [div_le_iff₀ hMatrixNonneg_3]; exact hsq
    have h3 := mul_le_mul_of_nonneg_right hZ1 hr0
    linarith
  have dirInProof_12 : expInProof_91 Q ^ 2 * polynomialIdentity_93 Q + 2 * expInProof_91 Q * polynomialIdentityMvPolynomial Q ≤ (11 * Q.subringInProof_16 ^ 2 * r * expInProof_91 Q) ^ 2 := by
    have hε0 := hDivPosIdentity_2.le
    have a := mul_le_mul_of_nonneg_left hPrimrecSuccIdentity (sq_nonneg (expInProof_91 Q))
    have b := mul_le_mul_of_nonneg_left subringIdentity_58 (by linarith : 0 ≤ 2 * expInProof_91 Q)
    have c := mul_le_mul_of_nonneg_left hSubringEqMulLeMulOfNonnegRight (by positivity : (0 : ℝ) ≤ 2 * expInProof_91 Q * 27 * Q.subringInProof_16 ^ 2 * δ)
    have hq : (0 : ℝ) ≤ δ * expInProof_91 Q ^ 2 := by positivity
    have d1 := mul_le_mul_of_nonneg_right ((hZ2.trans hSubringEqMulLeMulOfNonnegLeft).trans hSubringEqMulLeMulOfNonnegLeft_2) hq
    have d2 := mul_le_mul_of_nonneg_right hSubringEqMulLeMulOfNonnegLeft_2 hq
    have d3 : (0 : ℝ) ≤ Q.subringInProof_16 ^ 4 * (δ * expInProof_91 Q ^ 2) := by positivity
    have e : (11 * Q.subringInProof_16 ^ 2 * r * expInProof_91 Q) ^ 2 = 121 * (Q.subringInProof_16 ^ 4 * (δ * expInProof_91 Q ^ 2)) := by rw [← hr2Impl]; ring
    linarith
  have hNNRealEqBy : √(expInProof_91 Q ^ 2 * polynomialIdentity_93 Q + 2 * expInProof_91 Q * polynomialIdentityMvPolynomial Q) ≤ 11 * Q.subringInProof_16 ^ 2 * r * expInProof_91 Q :=
    (Real.sqrt_le_sqrt dirInProof_12).trans_eq (Real.sqrt_sq (by positivity))
  have hstepImpl := expBound_42 Q hb
  have t1 : mvPolynomialInProof_9 Q * Q.realInProof_3 ≤ M * Q.subringInProof_16 ^ 3 * r :=
    mul_le_mul hMvPolynomialIdentity_99 (idealInProof_70.trans hδr) hValuePos_26 (by positivity)
  have t2 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.o ≤ 20 * (M * Q.subringInProof_16 ^ 3 * r) := by
    have a := mul_le_mul hPowLeIdentity hPowIdentity_19 hUnfoldIdentity_11 (by positivity)
    have b := mul_le_mul hIntermediateFieldIdentity_8 hδr hValueNonneg.le hM0Impl
    have c := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 20 * Q.subringInProof_16 ^ 3)
    linarith
  have hA : mvPolynomialInProof_9 Q * radius (S.repEqZero Q.D.divisorsImage.X) + expInProof_91 Q * radius (S.polynomialIdentity (Q.xs Q.D.c₀)) ≤ 2 * M * Q.subringInProof_16 ^ 2 := by
    have a := mul_le_mul hMvPolynomialEqBy_24 logHeightInProof_10 hF0 (mul_nonneg hM0Impl hZ0.le)
    have b := mul_le_mul hMulLeOfLeOneLeftIdentity hyZ hy0 hM0Impl
    have c := mul_le_mul_of_nonneg_left hZ2 hM0Impl
    linarith
  have hA0Impl : 0 ≤ mvPolynomialInProof_9 Q * radius (S.repEqZero Q.D.divisorsImage.X) + expInProof_91 Q * radius (S.polynomialIdentity (Q.xs Q.D.c₀)) :=
    add_nonneg (mul_nonneg hMvPolynomialEqMulNonneg_2 hF0) (mul_nonneg hDivPosIdentity_2.le hy0)
  have t3Impl := mul_le_mul hPrimrecSuccIdentity_2 hA hA0Impl (by positivity : (0 : ℝ) ≤ 6 * Q.subringInProof_16 * r)
  have univPiFinset := mul_le_mul hSubringEqBy_19 hNNRealEqBy (Real.sqrt_nonneg _) (by linarith : (0 : ℝ) ≤ 2 * Q.subringInProof_16)
  have u1 := mul_le_mul_of_nonneg_right hSubringEqMulLeMulOfNonnegRight (by positivity : (0 : ℝ) ≤ Q.subringInProof_16 ^ 3 * r)
  have primrecGtUnpair := mul_le_mul_of_nonneg_right hSubringEqMulLeMulOfNonnegLeft_2 (mul_nonneg hr0 hDivPosIdentity_2.le)
  have key : expInProof_91 Q * conePairing Q.submonoidEndRes_2 Q.submonoidEndHaveIPrime_2 ≤ expInProof_91 Q * (conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity Q.u') + 88 * (Q.subringInProof_16 ^ 4 * r)) := by
    linarith only [hstepImpl, t1, t2, t3Impl, univPiFinset, u1, primrecGtUnpair]
  have hfin := le_of_mul_le_mul_left key hDivPosIdentity_2
  have f1 := mul_le_mul (hCardEqBy_30 4 (by norm_num)) hBaseIdentity_7 hr0 hSubringEqRpowNonneg
  have f2 : (0 : ℝ) ≤ Q.subringInProof_16 ^ (1000 : ℝ) * δ ^ ((1 : ℝ) / 8) := mul_nonneg hSubringEqRpowNonneg (Real.rpow_nonneg hValueNonneg.le _)
  linarith only [hfin, f1, f2]

end ZpowNonnegLoLeTheory

theorem neZeroLeExp : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] (N : ℕ) [NeZero N]
    (AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : ExtSpecSubgroupEquivToExtData w.toExt)
    (p : valuationSubringInProof L) (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p) (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S),
    ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo) →
    conePairing Q.submonoidEndRes_2 Q.submonoidEndHaveIPrime_2 ≤ conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity Q.u') + K * Q.subringInProof_16 ^ K * (Q.realInProof_3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro w sc g c σ₀ _ _ carrierInProof_13 carrierInProof_14 _ _ _ _ N _ AlgebraicNumbersImpl _ C _ _ cp p S Q hb
  exact ZpowNonnegLoLeTheory.matrixBound_270 Q hb

end ArtinLSeries.ResidueInvariance
