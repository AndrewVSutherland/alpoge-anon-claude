module
public import P.ResidueBoxFamilies.RationalPointProperty.DimGen
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog2
public import P.ResidueBoxFamilies.ParameterRegimes.ACondition
public import P.ResidueBoxFamilies.ProductApproximation.ExpLeLog2
public import P.ResidueBoxFamilies.ProductApproximation.LogBound4
public import P.ResidueBoxFamilies.BoxSideParameters.LeTransMaxBound
public import P.ResidueBoxFamilies.ProductApproximation.ExceptionalLeLogHeight2
public import P.ResidueBoxFamilies.ProductApproximation.AddLeLog
public import P.ResidueBoxFamilies.ProductApproximation.LogLePow
public import P.ResidueBoxFamilies.ProductApproximation.SqrtLePow
public import P.ResidueBoxFamilies.ProductApproximation.IdealBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory

open Classical

theorem artinLSeries_60 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.NeZeroAlgebraMapCondition := by
  obtain ⟨hPowBound_160, hB⟩ := ArtinLSeries.Base.dimGen hH hT
  obtain ⟨hMulNonneg_8, hClog_5, K, hK1, hW⟩ := expLeLog_4 hH
  refine ⟨max hPowBound_160 hMulNonneg_8, 1 / 500, by norm_num, ?_⟩
  intro ce hce C₁ C₂ cg hC₂
  obtain ⟨cW, hW⟩ := hW ce (le_trans (le_max_right _ _) hce)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 8 * |C₁| + 28 := ⟨_, rfl⟩
  have hClog_2 : 0 < C₀ := by rw [hC₀]; positivity
  obtain ⟨realInProof_101, hValueNonneg_48, hB⟩ := hB ce (le_trans (le_max_left _ _) hce) C₀ (1 / 20) hClog_2 (by norm_num) le_rfl
  obtain ⟨C, C', hValueNonneg_47, hC', hB⟩ := hB (C₂ + 4)
  have hC0Impl : 0 ≤ C := by linarith
  refine ⟨max 6 (K * (2 * C' + 1)), ?_⟩
  intro ϑ A hValuePos_4
  obtain ⟨Ab, hAb⟩ : ∃ Ab : ℝ, Ab = |A| + 8 * |C₁| + 28 := ⟨_, rfl⟩
  have hAbsNonnegIdentity_13 : 28 ≤ Ab := by rw [hAb]; linarith [abs_nonneg A, abs_nonneg C₁]
  have hAbsNonnegIdentity_11 : C₀ ≤ Ab := by rw [hAb, hC₀]; linarith [abs_nonneg A]
  obtain ⟨hb, coneInProof_47, hB⟩ := hB ϑ Ab hValuePos_4
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌈2 * |C₁|⌉₊ + 3 := ⟨_, rfl⟩
  have hP1 : 2 * |C₁| + 3 ≤ (P : ℝ) := by
    rw [hP]; push_cast; linarith [Nat.le_ceil (2 * |C₁|)]
  have hP2 : (P : ℝ) ≤ 2 * |C₁| + 4 := by
    rw [hP]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * |C₁| by positivity)]
  have hdimLe : 1 ≤ P := by omega
  obtain ⟨realInProof_138, hMaxInProof_13⟩ : ∃ realInProof_138 : ℕ, realInProof_138 = max hClog_5 1 := ⟨_, rfl⟩
  have hLeMaxRightIdentity_31 : 1 ≤ realInProof_138 := by rw [hMaxInProof_13]; exact le_max_right _ _
  have hLeMaxLeftIdentity_24 : hClog_5 ≤ realInProof_138 := by rw [hMaxInProof_13]; exact le_max_left _ _
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = realInProof_101 + 2 * |C₁| + 8 := ⟨_, rfl⟩
  refine ⟨max hb (max (realInProof_138 * b₀) (2 * Ab)), lt_max_of_lt_left coneInProof_47, ?_⟩
  intro a
  obtain ⟨hClog_4, cBImpl, hB⟩ := hB a
  obtain ⟨b, hbdImpl⟩ : ∃ b : ℝ, b = b₀ + |a| + |hClog_4| + 2 * realInProof_101 + 6 := ⟨_, rfl⟩
  obtain ⟨cS, hcSImpl⟩ : ∃ cS : ℕ, cS = cW + 3000000 + cg + 1 := ⟨_, rfl⟩
  refine ⟨1000 * b + 2 * realInProof_101 + |hClog_4| + 2 * |C₁| + 20, max cBImpl (cS * ⌈b⌉₊), ?_⟩
  intro B
  obtain ⟨hClog_7, hB⟩ := hB B
  obtain ⟨hSubringConditionLogBound, -, hS⟩ := ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.logBound_198 realInProof_138 cS ϑ (10 ^ 6 * (C + P + 2)) B hValuePos_4 hLeMaxRightIdentity_31 (by omega)
  obtain ⟨hMaxExp, hN⟩ := RpowNonnegRpowAddTheory.xLePow_32 hValuePos_4 (max (max (10 ^ 4) (Real.exp 1)) (max C' (max C (4 * K))))
    (max (max (Real.exp 700) (10 ^ 5)) (10 * K))
  refine ⟨max hClog_7 (max hSubringConditionLogBound hMaxExp), ?_⟩
  intro x hx η hAddIdentity_16 hMulIdentity_108 n hn1 hn2
  have hxNImpl : hMaxExp ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hAddLeX, hExpEqTransLe⟩ := hN x hxNImpl
  have hPowLeX_3 : (10 : ℝ) ^ 4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hAddLeX
  have hXBound_7 : C' ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hAddLeX
  have hValueNonneg_34 : C ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hAddLeX
  have hKx : 4 * K ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hAddLeX
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)).trans_eq (Real.rpow_one x))
  have logInProof_151 : max (max (Real.exp 700) (10 ^ 5)) (10 * K) ≤ (n : ℝ) := hExpEqTransLe.trans hn1
  have hPowEqLeTrans_12 : (10 : ℝ) ^ 5 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) logInProof_151
  have hNatDegreeNeCastNeZero : 10 * K ≤ (n : ℝ) := le_trans (le_max_right _ _) logInProof_151
  have hltImpl : 700 ≤ Real.log n := by
    have h1 : Real.exp 700 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) logInProof_151
    have := Real.log_le_log (Real.exp_pos 700) h1
    rwa [Real.log_exp] at this
  have hStepIdentity_5 : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hLeTransIdentity_3 : 1 ≤ n := by omega
  have hRpowOne : (1 : ℝ) ≤ n := by exact_mod_cast hLeTransIdentity_3
  have hL0Impl : 0 ≤ Real.log (n : ℝ) := by linarith
  have hLe_52 : η ≤ x ^ (-(2 * Ab)) :=
    hMulIdentity_108.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_trans (le_max_right _ _) (le_max_right _ _))))
  have polynomialCondition_13 : η ≤ x ^ (-hb) := hMulIdentity_108.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have hSBound_7 : η ≤ x ^ (-((realInProof_138 : ℝ) * b₀)) :=
    hMulIdentity_108.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hValueNonneg_21 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hAddIdentity_16
  have hPowBound_101 : η ≤ x⁻¹ := by
    refine hLe_52.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hLe_72 : η ≤ 1 / 10 ^ 4 := hPowBound_101.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hPowLeX_3)
  have hOneBound_22 : η ≤ 1 := by linarith
  obtain ⟨mulIdentity, eq, eq₁, hSqrtEqOneLeSqrt, hMulIdentity_546, heq, hEqBound_3, heq2, hB⟩ :=
    hB x (le_trans (le_max_left _ _) hx) η hAddIdentity_16 polynomialCondition_13 n hn1 hn2
  obtain ⟨hOneStrictBound_3, hCardBound_13⟩ := RpowNonnegRpowAddTheory.logBound_149 (n := n) hLeTransIdentity_3 hValueNonneg_48.le
  obtain ⟨h2aImpl, h2b⟩ := RpowNonnegRpowAddTheory.powLeClog hStepIdentity_5 hdimLe
  obtain ⟨hk0Impl, hX⟩ := RpowNonnegRpowAddTheory.logLeExp_4 (n := n) hLeTransIdentity_3 hValueNonneg_48.le hValueNonneg_21 hOneBound_22
  have hAddEqLeOfEq : realInProof_101 + 2 * |C₁| + 8 ≤ b₀ := le_of_eq hb₀.symm
  have hb0Impl : 0 ≤ b := by rw [hbdImpl, hb₀]; positivity
  have hbnImpl : 2 * realInProof_101 + |hClog_4| + 14 ≤ b := by rw [hbdImpl, hb₀]; linarith [abs_nonneg C₁, abs_nonneg a]
  have hLtOfLeOfLtIdentity_7 : 2 ≤ b₀ := by rw [hb₀]; linarith [abs_nonneg C₁]
  have hAbsNonnegIdentity_12 : b₀ ≤ b := by rw [hbdImpl]; linarith [abs_nonneg a, abs_nonneg hClog_4]
  have hab : a ≤ b := by rw [hbdImpl, hb₀]; linarith [abs_nonneg C₁, abs_nonneg hClog_4, le_abs_self a]
  have hPowIdentity_576 : 1 ≤ ⌈(x ^ b) ^ 1000⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos (Real.rpow_pos_of_pos hx0 b) 1000)).ne'
  have h2h : (10 : ℝ) ^ 5 ≤ 2 ^ Nat.clog 2 (n ^ P) :=
    hPowEqLeTrans_12.trans ((le_self_pow₀ hRpowOne (by omega)).trans h2aImpl)
  have heightLeFinrank := RpowNonnegRpowAddTheory.logLeExp_3 hx3 hLeTransIdentity_3 hnx hValueNonneg_48.le hC0Impl hValueNonneg_34 hP2 h2b hAddEqLeOfEq
  have hnm := RpowNonnegRpowAddTheory.cardLeSqrt_3 (κ := ⌈((n : ℝ) ^ (-realInProof_101))⁻¹ ^ 2⌉₊) (N := mulIdentity) (by linarith) hLeTransIdentity_3 hnx hValueNonneg_48.le hCardBound_13
    hMulIdentity_546 hC' hXBound_7 hbnImpl
  have hG : (⌈C₂ * Real.log n⌉₊ : ℝ) + 1 ≤ C₂ * Real.log n + 2 := by
    linarith [Nat.ceil_lt_add_one (mul_nonneg hC₂ hL0Impl)]
  have edgeInProof_6 : Nonempty (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) n (Nat.clog 2 (n ^ P))) := cardCardPosIff h2h
  refine ⟨n, Fin ⌈(x ^ b) ^ 1000⌉₊ × ArtinLSeriesCutOutInWeightCarrier (Fin ⌈((n : ℝ) ^ (-realInProof_101))⁻¹ ^ 2⌉₊ × Fin mulIdentity) (1 / 20) n
      (Nat.clog 2 (n ^ P)), inferInstance, inferInstance,
    ⟨(⟨0, hPowIdentity_576⟩, ((⟨0, hOneStrictBound_3⟩, ⟨0, hSqrtEqOneLeSqrt⟩), Classical.choice edgeInProof_6))⟩,
    fun α => rangeFilter_12 η (1 / 20) n (Nat.clog 2 (n ^ P)) α.2, ⌈C₂ * Real.log n⌉₊, 6 * n,
    by linarith, le_rfl, ?_, ?_, fun ℓ k => rangeFilterLeR _ _ _ _ ℓ.2 k, ?_, Nat.le_ceil _, ?_, ?_, ?_⟩
  · intro ℓ k hk
    exact rangeFilter_27 hValueNonneg_21 (by norm_num) (by norm_num) ℓ.2 k hk
  · have hp := expConditionRangeFilter (Φ := Fin ⌈((n : ℝ) ^ (-realInProof_101))⁻¹ ^ 2⌉₊ × Fin mulIdentity) (h₀ := Nat.clog 2 (n ^ P)) hValueNonneg_21 hLe_72 hLeTransIdentity_3
    exact ⟨fun ℓ k h1 h2 => hp.1 ℓ.2 k h1 h2, fun ℓ k hk => hp.2 ℓ.2 k hk⟩
  · exact RpowNonnegRpowAddTheory.finrankLeNcard (by linarith) hLeTransIdentity_3 hnx hValueNonneg_48.le hb0Impl hCardBound_13 hMulIdentity_546 hP2 h2b
      (Nat.ceil_lt_add_one (pow_nonneg (Real.rpow_nonneg hx0.le b) 1000)).le
  · linarith [hG, mul_nonneg hC₂ hL0Impl]
  · exact (RpowNonnegRpowAddTheory.exceptionalLeLogHeight hK1 hC' hLeTransIdentity_3 (by linarith)).2
  intro w sc h hs hscImpl
  subst hscImpl
  have hsB : AddBoundThinThinData ce cBImpl B x sc h := ArtinLSeries.CutOutInWeightImpl.PostCarrier.leTransMaxBound hx1 (le_max_left _ _) hs
  have hsS : AddBoundThinThinData ce (cS * ⌈b⌉₊) B x sc h := ArtinLSeries.CutOutInWeightImpl.PostCarrier.leTransMaxBound hx1 (le_max_right _ _) hs
  obtain ⟨hSt, hKs⟩ := hS (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx) hsS hn1 hn2 hLtOfLeOfLtIdentity_7 hAbsNonnegIdentity_12 hab
    hAddIdentity_16 hSBound_7 hnm.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hsS.hPowLeH
  have listHeightLog : (0 : ℝ) ≤ h := by linarith
  have hhT : 1 ≤ Real.log (h * sc.T) := by
    have h1 : Real.exp 1 ≤ h * sc.T := by
      have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ sc.T) hh1Impl
      linarith [Real.exp_one_lt_d9, sc.tEqLeSelfPowLe]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hArtinLSeriesIdentity_8 := ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.MetricSpaceCountablePolynomialDep.mono hx1 (show cW ≤ cS by omega) hLeMaxLeftIdentity_24 le_rfl hSt
  have ht0Impl : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
  obtain ⟨ci⟩ := hB w sc h (2 / 5 * sc.T ^ (1 / 1000 : ℝ)) hsB le_rfl (by omega) (by linarith) le_rfl
  have hcop := RpowNonnegRpowAddTheory.powLeSqrt_5 hSt.step.ge (show 3000000 ≤ cS by omega) hSt.step.pow_le
  have hmodImpl := RpowNonnegRpowAddTheory.addLeLog_21 (G := ⌈C₂ * Real.log sc.n⌉₊) hC₂ hValueNonneg_48.le hltImpl hEqBound_3 (Real.exp_pos _) hX hG
  have valuationAlgebraMap_5 := RpowNonnegRpowAddTheory.maxBound_3 hx1 hLeTransIdentity_3 hnx hK1 hNatDegreeNeCastNeZero hP1 hP2 h2aImpl h2b hC₀.ge hAbsNonnegIdentity_11 hValueNonneg_21 hLe_52
  have hlowImpl := RpowNonnegRpowAddTheory.sqrtLePow_3 hx1 (by linarith) hKx hnx h2b hP2 hAb.ge hValueNonneg_21 hLe_52
  haveI : Nonempty (Fin ⌈((sc.n : ℝ) ^ (-realInProof_101))⁻¹ ^ 2⌉₊ × Fin mulIdentity) := ⟨(⟨0, hOneStrictBound_3⟩, ⟨0, hSqrtEqOneLeSqrt⟩)⟩
  refine ⟨RpowNonnegRpowAddTheory.logBound_250 coefficientNormInProof hh1Impl (show cg + 1 ≤ cS by omega) hSt.hLogBound_8 hStepIdentity_5, ?_⟩
  refine RpowNonnegRpowAddTheory.matrixMatrixUnfold listHeightLog (RpowNonnegRpowAddTheory.exceptionalLeLogHeight hK1 hC' hLeTransIdentity_3 (by linarith)).1 le_rfl hcop.2.1
    (valuationAlgebraMap_5.trans (Real.rpow_le_rpow_of_exponent_le hRpowOne (neg_le_neg (le_abs_self C₁)))) hcop.2.2
    (hlowImpl.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_abs_self A))))
    (hW (x := x) (carrierInProof_13 := x ^ b₀) (Θ := x ^ b) (h₀ := Nat.clog 2 (sc.n ^ P)) (N := ⌈(x ^ b) ^ 1000⌉₊)
      (G := ⌈C₂ * Real.log sc.n⌉₊) (eq := eq) (eq₁ := eq₁) (e'' := eq₁ - 3 * (1200 * sc.n) - 6 * sc.n)
      (MatrixMulApplyCondition := C' * (sc.n : ℝ) ^ 2 * Real.log sc.n) (matrixE := C' * sc.n * Real.log sc.n)
      hx1 hArtinLSeriesIdentity_8 ⟨by linarith, by norm_num, by norm_num, hValueNonneg_21, by linarith, hLeTransIdentity_3, hk0Impl⟩ hk0Impl (hX.trans heightLeFinrank.2.2) ci
      (by linarith) (by linarith) (by positivity) hnm.2.1 ?d0 ?natDegreeLeIffCoeffEqZeroCoeffEq ?e0 (le_of_eq (by ring))
      (Real.rpow_nonneg (by linarith) _) (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
      (Real.sqrt_nonneg _) ?v0 ?submoduleZMod_6 hnm.2.2.2 (Real.rpow_nonneg hx0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)) (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_le_one_of_one_le_of_nonpos hRpowOne (by linarith)) (heq2.trans heightLeFinrank.1) heq (hmodImpl.2.2.2.trans heq)
      (by rw [mulIdentity_308]; exact hmodImpl.1) hmodImpl.2.1 hmodImpl.2.2.1
      (RpowNonnegRpowAddTheory.logLePow_11 hx3 hnx hLeTransIdentity_3 hC0Impl heq2 hh1Impl coefficientNormInProof (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]) hKs) (Nat.le_ceil _) hcop.1 h2h heightLeFinrank.2.1
      (RpowNonnegRpowAddTheory.eNNRealLeCons hx3 hnx hLeTransIdentity_3 h2b hhT (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]) hKs)
      (valuationAlgebraMap_5.trans (Real.rpow_le_one_of_one_le_of_nonpos hRpowOne (neg_nonpos.mpr (abs_nonneg _))))
      (hlowImpl.trans (Real.rpow_le_one_of_one_le_of_nonpos hx1 (neg_nonpos.mpr (abs_nonneg _)))))
  case d0 => exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC'.le listHeightLog) (Nat.cast_nonneg _)) (sq_nonneg _)) hL0Impl
  case natDegreeLeIffCoeffEqZeroCoeffEq =>
    calc _ = h * (C' * (Fintype.card ((Fin ⌈((sc.n : ℝ) ^ (-realInProof_101))⁻¹ ^ 2⌉₊ × Fin mulIdentity) × Fin (sc.n + 1)) : ℝ) *
          (sc.n : ℝ) ^ 2 * Real.log sc.n) := by ring
      _ ≤ h * x ^ b := mul_le_mul_of_nonneg_left hnm.2.2.1 listHeightLog
  case e0 => exact mul_nonneg (mul_nonneg hC'.le (sq_nonneg _)) hL0Impl
  case v0 => exact mul_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg _)) hL0Impl
  case submoduleZMod_6 =>
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hL0Impl)]
    exact le_of_eq (by ring)

end ArtinLSeries.CutOutInWeightImpl.PermCondition
