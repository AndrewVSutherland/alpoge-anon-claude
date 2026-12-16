module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MLeNNeZero
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.CastCharZeroIntegerData
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistInvLeOneOfOneLe
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.WLeMatrix
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixBound
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.CountableMvPolynomial
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixBound2
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PowLeSqrt
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.Sector
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixBound3
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem SumMapToListFoldrConsTheory_2.mulIdentity_1110 (E : LocalResolutionData L) : (E.A : ℝ) = E.g.β * E.Z := by
  unfold LocalResolutionData.A
  exact Real.coe_toNNReal _ (mul_nonneg E.g.hValuePos.le (le_trans (by norm_num) E.hZBound))

theorem SumMapToListFoldrConsTheory_2.logLeMax (E : LocalResolutionData L) (k : ℕ) :
    (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.hValuePos
  have he : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos hZ0 k)
  set existsEqNegOfNatSmul : ℝ := E.Z⁻¹ with hzi
  have hInvEqZeroDistinct : 0 < existsEqNegOfNatSmul := inv_pos.mpr hZ0
  have hByIdentity_578 : existsEqNegOfNatSmul ≤ 1 / 100 := by
    rw [hzi]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hMulEqMulInvCancel_4 : E.Z * existsEqNegOfNatSmul = 1 := mul_inv_cancel₀ hZ0.ne'
  have hw : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * existsEqNegOfNatSmul * existsEqNegOfNatSmul := by
    rw [hzi, pow_add, mul_inv, pow_two, mul_inv]; ring
  rw [SumMapToListFoldrConsTheory_2.mulIdentity_1110, hw]
  have hsmImpl : existsEqNegOfNatSmul + 2 * (existsEqNegOfNatSmul * existsEqNegOfNatSmul) ≤ 1 := by nlinarith
  have hbe : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  have h1 : E.g.β * E.Z * ((E.Z ^ k)⁻¹ * existsEqNegOfNatSmul * existsEqNegOfNatSmul) = E.g.β * (E.Z ^ k)⁻¹ * existsEqNegOfNatSmul := by
    linear_combination (E.g.β * (E.Z ^ k)⁻¹ * existsEqNegOfNatSmul) * hMulEqMulInvCancel_4
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left hsmImpl hbe]

theorem SumMapToListFoldrConsTheory_2.matrixBound_243 {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} {ξ α k ζ : N.F} {t : ℝ≥0} (ht : 1 ≤ t)
    {e R : ℝ} (he : 0 ≤ e) (hR : 0 ≤ R) (hd : dist ξ α ≤ radius k) (hk : radius k ^ 2 - e ≤ conePairing ξ k)
    (hα : conePairing α (ζ ⊞₂ t • k) ≤ (1 + t) * e + R * e) :
    conePairing ξ ζ ≤ conePairing k ζ + radius ζ ^ 2 / (2 * t) + 2 * t * ((2 + R) * e) := by
  have ht0Impl : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos ht
  have ht1Impl : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine ArtinLSeries.LamDenseIsDenseLamData.matrixEqCone ht0Impl hd ?_ ?_
  · nlinarith [mul_nonneg hR he]
  · have h := mul_nonneg (sub_nonneg.2 ht1Impl) (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + R) he)
    nlinarith

theorem SumMapToListFoldrConsTheory_2.powLeMul_55 {D W : ℝ} (hD : 1 ≤ D) (hW : 1 ≤ W) :
    (D ^ 3 * W ^ 2)⁻¹ + D ^ 2 / (2 * (D ^ 2 * W)) + 2 * (D ^ 2 * W) * ((2 + D) * (D ^ 3 * W ^ 2)⁻¹) ≤
      8 * W⁻¹ := by
  have hD0 : 0 < D := by linarith
  have hPolynomialGtAlgebraMap : 0 < W := by linarith
  have frameInProof_9 : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ hD
  have h1 : (D ^ 3 * W ^ 2)⁻¹ ≤ W⁻¹ := by
    apply inv_anti₀ hPolynomialGtAlgebraMap
    nlinarith
  have h2 : D ^ 2 / (2 * (D ^ 2 * W)) = W⁻¹ / 2 := by
    field_simp
  have h3 : 2 * (D ^ 2 * W) * ((2 + D) * (D ^ 3 * W ^ 2)⁻¹) = (4 / D + 2) * W⁻¹ := by
    field_simp
    ring
  have h4 : 4 / D ≤ 4 := div_le_self (by norm_num) hD
  have coeffReverse : 0 ≤ W⁻¹ := by positivity
  rw [h2, h3]
  nlinarith

theorem SumMapToListFoldrConsTheory_2.linearIndependentGtPow_2 {Z : ℝ} (hZImpl : 100 ≤ Z) (N k : ℕ) :
    Z ^ (2 * N + k + 6) = (Z ^ N) ^ 2 * Z ^ (k + 6) ∧ Z ^ (3 * N + 2 * k + 12) = (Z ^ N) ^ 3 * (Z ^ (k + 6)) ^ 2 ∧
      8 * (Z ^ (k + 6))⁻¹ ≤ (Z ^ (k + 2))⁻¹ ∧ Z * (Z ^ (k + 6))⁻¹ ≤ (Z ^ (k + 2))⁻¹ := by
  have hZ0 : 0 < Z := by linarith
  have hW : Z ^ (k + 6) = Z ^ (k + 2) * Z ^ 4 := by rw [← pow_add]
  have hP : 0 < Z ^ (k + 2) := pow_pos hZ0 _
  have hPowEqLeSelfPow : 8 ≤ Z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hZImpl 4]
  have hPowEqPowLePowLeft_17 : Z ≤ Z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hZImpl 3]
  refine ⟨by rw [← pow_mul, ← pow_add]; congr 1; ring, by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring, ?_, ?_⟩
  · have hi : 0 < (Z ^ (k + 2))⁻¹ := inv_pos.mpr hP
    have h8Impl : 8 * (Z ^ 4)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hPowEqLeSelfPow
    rw [hW, mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h8Impl hi.le]
  · have hi : 0 < (Z ^ (k + 2))⁻¹ := inv_pos.mpr hP
    have h4 : Z * (Z ^ 4)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hPowEqPowLePowLeft_17
    rw [hW, mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h4 hi.le]

set_option maxHeartbeats 800000 in
theorem matrixBound_209 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, (E.A : ℝ) * F.distBound_89 - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (F.matrixInProof_23 j) (F.commuteIdentity j) - E.S.b F.subgroupEquiv_3 (F.commuteIdentity j) := by
  intro κ k
  obtain ⟨κ', cN, submoduleCondition_69⟩ := SumMapToListFoldrConsTheory_2.powEqSpanUniv (L := L) κ
  obtain ⟨hHst_10, hCwImpl⟩ := valuationPrimesEqPow (L := L) κ
  obtain ⟨hHst_11, integerInProof_15⟩ := matrixEqDistBound (L := L)
  obtain ⟨hHst_12, hSubalgebraIdentity_5⟩ := residueIdentityLeTop (L := L)
  obtain ⟨countablePolynomial, hP⟩ := SumMapToListFoldrConsTheory_2.matrixBound_200 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨hDistBound_27, logHeightInProof_8⟩ := distBound_250 hH (2 * (κ' + κ + 1) + k + 6) (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨hMatrixBound_30, qParamInProof_5⟩ := matrixBound_134 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨hHst_4, hSt⟩ := wLeMatrix_3 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨cUImpl, hU⟩ := matrixBound_114 (L := L) (κ + 1) (k + 2)
  refine ⟨cN + hHst_10 + hHst_11 + hHst_12 + countablePolynomial + hDistBound_27 + hMatrixBound_30 + hHst_4 + cUImpl, fun E hE F hM j => ?_⟩
  have epInProof_3 : ∀ c', c' ≤ cN + hHst_10 + hHst_11 + hHst_12 + countablePolynomial + hDistBound_27 + hMatrixBound_30 + hHst_4 + cUImpl → E.SubringLamCondition c' := fun _ h => hE.mono h
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  set N := κ' + κ + 1 with hN
  obtain ⟨hRangeEqOneLePow, hpow2, hAckEqAckLeAck_2, conjInProof_6⟩ := SumMapToListFoldrConsTheory_2.linearIndependentGtPow_2 hZImpl N k
  set a := 2 * N + k + 6 with ha
  obtain ⟨hp0, -, hnp, -⟩ := submoduleCondition_69 E (epInProof_3 cN (by omega)) F hM
  obtain ⟨hLeRflIdentity_7, -, -, -⟩ := hSubalgebraIdentity_5 E (epInProof_3 hHst_12 (by omega)) F
  have hHst_2 : E.MatrixPosCardBitsData F.m F.polynomialMvPolynomial F.q := hLeRflIdentity_7 F.polynomialMvPolynomial (by simp) F.q (by simp)
  have hfSImpl : E.MatrixPosCardBitsData F.m F.s F.q := hLeRflIdentity_7 F.s (by simp) F.q (by simp)
  obtain ⟨-, -, -, hHst_7, -⟩ := hHst_2
  obtain ⟨-, -, -, hHst_9, -⟩ := hfSImpl
  have hC := hCwImpl E (epInProof_3 hHst_10 (by omega)) F hM 1 le_rfl
  rw [F.unfoldSpanIdentityEq_3] at hC
  obtain ⟨-, hC0Impl, hnCImpl⟩ := hC
  have hs1 : (Pi.single j (1 : ℝ≥0) : Fin F.M → ℝ≥0) ≤ 1 := by
    intro i; simp only [Pi.one_apply, Pi.single_apply]; split_ifs <;> simp
  have hTotalDegreeLePow := hCwImpl E (epInProof_3 hHst_10 (by omega)) F hM (Pi.single j 1) hs1
  rw [F.singleEqMatrix_2 j] at hTotalDegreeLePow
  obtain ⟨-, hMvPolynomialIdentity_47, -⟩ := hTotalDegreeLePow
  have hMatrixEqDistBound : radius (F.matrixInProof_23 j) = F.distBound_5 := integerInProof_15 E (epInProof_3 hHst_11 (by omega)) F j
  obtain ⟨hCountablePolynomial_2, -⟩ := hP E (epInProof_3 countablePolynomial (by omega)) F hM
  have hHst_3 := hCountablePolynomial_2 j
  have hu0 : (F.p ⊞₂ F.matrixInProof_23 j).firstMoment = 0 := by rw [L2Filtration.addIdentity, hp0, hMvPolynomialIdentity_47, add_zero]
  have hpi := qParamInProof_5 E (epInProof_3 hMatrixBound_30 (by omega)) F hM j
  obtain ⟨tt, httImpl⟩ : ∃ tt : ℝ≥0, (tt : ℝ) = E.Z ^ a := ⟨⟨E.Z ^ a, by positivity⟩, rfl⟩
  have hNNRealIdentity_17 : 1 ≤ tt := by rw [← NNReal.coe_le_coe, NNReal.coe_one, httImpl]; exact one_le_pow₀ hZ1
  have hMLtA : (F.M : ℝ) ≤ E.Z ^ a := hM.trans (pow_le_pow_right₀ hZ1 (by omega))
  have hpb := logHeightInProof_8 E (epInProof_3 hDistBound_27 (by omega)) F hMLtA j tt hNNRealIdentity_17 httImpl.le
  have hwt : (fun i : Fin F.M => if i = j then (1 : ℝ≥0) else (1 + tt)⁻¹) ≤ 1 := by
    intro i
    simp only [Pi.one_apply]
    split_ifs
    · exact le_rfl
    · exact inv_le_one_of_one_le₀ le_self_add
  have hst := hSt E (epInProof_3 hHst_4 (by omega)) F hM F.polynomialMvPolynomial F.s _ hHst_7 hHst_9 (residueIdentityEqAdd F).2.1 (fun _ _ _ => le_rfl) hwt
  have hst' : conePairing (E.S.polynomialIdentity F.p) (E.S.polynomialIdentity (F.CastCharZeroIntegerData fun i => if i = j then 1 else (1 + tt)⁻¹)) ≤
      (E.Z ^ (3 * N + 2 * k + 12))⁻¹ := hst
  have hx : F.commuteIdentity j = E.S.isUnitIffEval (E.A • (F.p ⊞₂ F.matrixInProof_23 j)) := rfl
  have h2 := hU E (epInProof_3 cUImpl (by omega)) F.C (F.p ⊞₂ F.matrixInProof_23 j) hC0Impl hu0 hnCImpl
  rw [← hx] at h2
  have hb : conePairing (F.matrixInProof_23 j).shiftByNegFirstMoment (E.A • (F.p ⊞₂ F.matrixInProof_23 j)).shiftByNegFirstMoment ≤ E.S.b (F.matrixInProof_23 j) (F.commuteIdentity j) :=
    (E.S.surjectiveIffValuation.matrixEqDist _ _).1
  rw [ZeroFreeHalfPlane.xIdentity_3 hMvPolynomialIdentity_47, L2Filtration.eqOrNeFieldSimpEq, ZeroFreeHalfPlane.xIdentity_3 hu0, matrixIdentity_2] at hb
  have prodMulDistribHprod := matrixBound (F.matrixInProof_23 j) F.p (F.matrixInProof_23 j)
  rw [matrixEqPow, hMatrixEqDistBound] at prodMulDistribHprod
  have hSubgroupEquivEqCommuteIdentity : E.S.b F.subgroupEquiv_3 (F.commuteIdentity j) = (F.M : ℝ)⁻¹ * E.S.b F.C (F.commuteIdentity j) := by
    have h := E.S.surjectiveIffValuation.natAbsEqMul ((F.M : ℝ≥0)⁻¹) 0 F.C (F.commuteIdentity j)
    rw [L2Filtration.natAbsEqX] at h
    simpa [NeZeroSubmoduleExpIdentityMLeNData.subgroupEquiv_3] using h
  have hd : dist (E.S.polynomialIdentity (F.p ⊞₂ F.matrixInProof_23 j)) (E.S.polynomialIdentity F.p) ≤ radius (E.S.polynomialIdentity (F.matrixInProof_23 j)) := by
    calc _ ≤ dist (F.p ⊞₂ F.matrixInProof_23 j) F.p := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 E.S _ _
      _ = radius (F.matrixInProof_23 j) := by rw [dist_comm, distIdentity_4]
      _ = _ := (ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S _).symm
  have hkkImpl := IsGaloisTopTheory.matrixBound_105 E.S (F.matrixInProof_23 j) F.p
  rw [boxMidIdentityEq (F.matrixInProof_23 j) F.p] at hkkImpl
  have hPowEqPowLePowRight_188 : radius F.C ≤ E.Z ^ N := hnCImpl.trans (pow_le_pow_right₀ hZ1 (by omega))
  have hPowEqPowLePowRight_202 : radius F.p ≤ E.Z ^ N := hnp.trans (pow_le_pow_right₀ hZ1 (by omega))
  set e := (E.Z ^ (3 * N + 2 * k + 12))⁻¹ with he
  set D := E.Z ^ N with hD
  set W := E.Z ^ (k + 6) with hW
  have he0 : 0 ≤ e := by positivity
  have hD1 : (1 : ℝ) ≤ D := one_le_pow₀ hZ1
  have hW1Impl : (1 : ℝ) ≤ W := one_le_pow₀ hZ1
  have frameInProof_9 : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ hD1
  have heq : e = (D ^ 3 * W ^ 2)⁻¹ := by rw [he, hpow2]
  have heW : e ≤ W⁻¹ := by
    rw [heq]
    exact inv_anti₀ (by positivity)
      ((le_self_pow₀ hW1Impl (by norm_num : (2 : ℕ) ≠ 0)).trans (le_mul_of_one_le_left (by positivity) frameInProof_9))
  have ha0 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have filterInProof_54 : 0 ≤ E.g.β := E.g.hValuePos.le
  have hk : radius (E.S.polynomialIdentity (F.matrixInProof_23 j)) ^ 2 - e ≤ conePairing (E.S.polynomialIdentity (F.p ⊞₂ F.matrixInProof_23 j)) (E.S.polynomialIdentity (F.matrixInProof_23 j)) := by
    rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S]
    linarith
  have hα : conePairing (E.S.polynomialIdentity F.p) (E.S.polynomialIdentity F.C ⊞₂ tt • E.S.polynomialIdentity (F.matrixInProof_23 j)) ≤ (1 + tt) * e + D * e := by
    have h1 := ArithmeticProofFramework.RadialMetricAction.matrixLeDist (E.S.polynomialIdentity F.p) (E.S.polynomialIdentity F.C ⊞₂ tt • E.S.polynomialIdentity (F.matrixInProof_23 j))
      ((1 + tt) • E.S.polynomialIdentity (F.CastCharZeroIntegerData fun i => if i = j then 1 else (1 + tt)⁻¹))
    rw [matrixIdentity_2] at h1
    have hPolynomialIdentityEqArtinLSeries : radius (E.S.polynomialIdentity F.p) ≤ D := by rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S]; exact hPowEqPowLePowRight_202
    have h3 := mul_le_mul hPolynomialIdentityEqArtinLSeries hpb dist_nonneg (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hst' (show (0 : ℝ) ≤ ((1 + tt : ℝ≥0) : ℝ) by positivity)
    push_cast at h1 h4 ⊢
    linarith
  have hcone := SumMapToListFoldrConsTheory_2.matrixBound_243 (ξ := E.S.polynomialIdentity (F.p ⊞₂ F.matrixInProof_23 j)) (α := E.S.polynomialIdentity F.p)
    (k := E.S.polynomialIdentity (F.matrixInProof_23 j)) (ζ := E.S.polynomialIdentity F.C) hNNRealIdentity_17 he0 (by positivity : (0 : ℝ) ≤ D) hd hk hα
  rw [httImpl, hRangeEqOneLePow] at hcone
  have hPolynomialIdentityEqBy_5 : radius (E.S.polynomialIdentity F.C) ^ 2 ≤ D ^ 2 := by
    rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S]
    exact pow_le_pow_left₀ (valueNonneg _) hPowEqPowLePowRight_188 2
  have hq : radius (E.S.polynomialIdentity F.C) ^ 2 / (2 * (D ^ 2 * W)) ≤ D ^ 2 / (2 * (D ^ 2 * W)) :=
    div_le_div_of_nonneg_right hPolynomialIdentityEqBy_5 (by positivity)
  have hHst := SumMapToListFoldrConsTheory_2.powLeMul_55 hD1 hW1Impl
  rw [← heq] at hHst
  have hDistGtFam : conePairing (E.S.polynomialIdentity (F.matrixInProof_23 j)) (E.S.polynomialIdentity F.C) ≤ F.distBound_5 ^ 2 + e := by rw [matrixIdentity]; exact hpi
  have hI : conePairing (E.S.polynomialIdentity F.C) (E.S.polynomialIdentity (F.p ⊞₂ F.matrixInProof_23 j)) ≤ F.distBound_5 ^ 2 + (E.Z ^ (k + 2))⁻¹ := by
    rw [matrixIdentity]
    linarith
  have hMatrixNonneg : (E.A : ℝ) * e ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    rw [SumMapToListFoldrConsTheory_2.mulIdentity_1110]
    have h1 : E.Z * e ≤ E.Z * W⁻¹ := mul_le_mul_of_nonneg_left heW hZ0.le
    have := mul_le_mul_of_nonneg_left (h1.trans conjInProof_6) filterInProof_54
    linarith
  have hlowImpl : (E.A : ℝ) * F.distBound_5 ^ 2 - E.g.β * (E.Z ^ (k + 2))⁻¹ ≤ E.S.b (F.matrixInProof_23 j) (F.commuteIdentity j) := by
    have := mul_le_mul_of_nonneg_left (show F.distBound_5 ^ 2 - e ≤ conePairing (F.matrixInProof_23 j) (F.p ⊞₂ F.matrixInProof_23 j) by linarith) ha0
    linarith
  have hErrBound := SumMapToListFoldrConsTheory_2.logLeMax E k
  rw [hSubgroupEquivEqCommuteIdentity]
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.addBound_30
  have hBox_2 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
  have hInvLeOneOfOneLeIdentity_2 : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hw0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have hGenusIdentity : E.S.b F.C (F.commuteIdentity j) ≤ (E.A : ℝ) * F.distBound_5 ^ 2 + ((E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + E.g.β * (E.Z ^ (k + 2))⁻¹) := by
    have := mul_le_mul_of_nonneg_left hI ha0
    linarith
  have hMb := mul_le_mul_of_nonneg_left hGenusIdentity hBox_2
  have hM2 := mul_le_mul_of_nonneg_right hInvLeOneOfOneLeIdentity_2
    (show 0 ≤ (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + E.g.β * (E.Z ^ (k + 2))⁻¹ by positivity)
  have hρ : (E.A : ℝ) * F.distBound_89 = (E.A : ℝ) * F.distBound_5 ^ 2 - (F.M : ℝ)⁻¹ * ((E.A : ℝ) * F.distBound_5 ^ 2) := by
    simp only [NeZeroSubmoduleExpIdentityMLeNData.distBound_89]; ring
  rw [hρ]
  linarith

set_option maxHeartbeats 800000 in
theorem spanUnivBound_2 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.spanUniv_3 F.x' ≤ (E.A : ℝ) * radius F.spanUniv_3 ^ 2 + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨κ', cN, submoduleCondition_69⟩ := SumMapToListFoldrConsTheory_2.powEqSpanUniv (L := L) κ
  obtain ⟨hHst_10, hCwImpl⟩ := valuationPrimesEqPow (L := L) κ
  obtain ⟨hHst_12, hSubalgebraIdentity_5⟩ := residueIdentityLeTop (L := L)
  obtain ⟨countablePolynomial, hP⟩ := SumMapToListFoldrConsTheory_2.matrixBound_200 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨hDistBound_28, hAevalEqZero⟩ := distBound_223 hH (2 * (κ' + κ + 1) + k + 6) (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨hHst_4, hSt⟩ := wLeMatrix_3 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨hMatrixBound_29, hPY⟩ := matrixBound_123 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨cUImpl, hU⟩ := matrixBound_114 (L := L) κ' (k + 2)
  refine ⟨cN + hHst_10 + hHst_12 + countablePolynomial + hDistBound_28 + hHst_4 + hMatrixBound_29 + cUImpl, fun E hE F hM => ?_⟩
  have epInProof_3 : ∀ c', c' ≤ cN + hHst_10 + hHst_12 + countablePolynomial + hDistBound_28 + hHst_4 + hMatrixBound_29 + cUImpl → E.SubringLamCondition c' := fun _ h => hE.mono h
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  set N := κ' + κ + 1 with hN
  obtain ⟨hRangeEqOneLePow, hpow2, hAckEqAckLeAck_2, conjInProof_6⟩ := SumMapToListFoldrConsTheory_2.linearIndependentGtPow_2 hZImpl N k
  set a := 2 * N + k + 6 with ha
  obtain ⟨hp0, hSpanUnivIdentity_4, hnp, hSpanUnivEqElim⟩ := submoduleCondition_69 E (epInProof_3 cN (by omega)) F hM
  obtain ⟨hLeRflIdentity_7, -, -, -⟩ := hSubalgebraIdentity_5 E (epInProof_3 hHst_12 (by omega)) F
  have hHst_2 : E.MatrixPosCardBitsData F.m F.polynomialMvPolynomial F.q := hLeRflIdentity_7 F.polynomialMvPolynomial (by simp) F.q (by simp)
  obtain ⟨-, -, -, hHst_7, -⟩ := hHst_2
  have hwmImpl : (fun _ : Fin F.M => (F.M : ℝ≥0)⁻¹) ≤ 1 := fun _ =>
    inv_le_one_of_one_le₀ (by exact_mod_cast F.addBound_30)
  have hCm := hCwImpl E (epInProof_3 hHst_10 (by omega)) F hM _ hwmImpl
  rw [F.subgroupEquivIdentity_4] at hCm
  obtain ⟨-, hAddNonneg_3, hHst_8⟩ := hCm
  obtain ⟨-, hCountablePolynomial_3⟩ := hP E (epInProof_3 countablePolynomial (by omega)) F hM
  have hu0 : (F.p ⊞₂ F.subgroupEquiv_3).firstMoment = 0 := by rw [L2Filtration.addIdentity, hp0, hAddNonneg_3, add_zero]
  have hpy := (hPY E (epInProof_3 hMatrixBound_29 (by omega)) F hM).1
  obtain ⟨tt, httImpl⟩ : ∃ tt : ℝ≥0, (tt : ℝ) = E.Z ^ a := ⟨⟨E.Z ^ a, by positivity⟩, rfl⟩
  have hNNRealIdentity_17 : 1 ≤ tt := by rw [← NNReal.coe_le_coe, NNReal.coe_one, httImpl]; exact one_le_pow₀ hZ1
  have hMLtA : (F.M : ℝ) ≤ E.Z ^ a := hM.trans (pow_le_pow_right₀ hZ1 (by omega))
  obtain ⟨hmxImpl, hHst_5, hHst_6⟩ := hAevalEqZero E (epInProof_3 hDistBound_28 (by omega)) F hMLtA tt hNNRealIdentity_17 httImpl.le
  have hu1 : tt / (1 + tt) ≤ 1 := by rw [div_le_one (by positivity)]; exact le_add_self
  have hSubringIdentity_55 : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m ((tt / (1 + tt)) • F.polynomialMvPolynomial) := singleSumEqSingleEq hHst_7 hu1
  have hUS : ∀ τ j μ, ((tt / (1 + tt)) • F.polynomialMvPolynomial) τ j μ ≤ F.s τ j μ := by
    intro τ j μ
    have h1 := (residueIdentityEqAdd F).2.1 τ j μ
    calc ((tt / (1 + tt)) • F.polynomialMvPolynomial) τ j μ = (tt / (1 + tt)) * F.polynomialMvPolynomial τ j μ := rfl
      _ ≤ 1 * F.polynomialMvPolynomial τ j μ := mul_le_mul_of_nonneg_right hu1 zero_le
      _ = F.polynomialMvPolynomial τ j μ := one_mul _
      _ ≤ F.s τ j μ := h1
  have hst := hSt E (epInProof_3 hHst_4 (by omega)) F hM _ _ _ hSubringIdentity_55 hHst_5 hUS hHst_6 hwmImpl
  rw [F.subgroupEquivIdentity_4] at hst
  have hx : F.x' = E.S.isUnitIffEval (E.A • (F.p ⊞₂ F.subgroupEquiv_3)) := rfl
  have h2 := hU E (epInProof_3 cUImpl (by omega)) F.spanUniv_3 (F.p ⊞₂ F.subgroupEquiv_3) hSpanUnivIdentity_4 hu0 hSpanUnivEqElim
  rw [← hx] at h2
  have hd : dist (E.S.polynomialIdentity (F.p ⊞₂ F.subgroupEquiv_3)) (E.S.polynomialIdentity F.subgroupEquiv_3) ≤ radius (E.S.polynomialIdentity F.p) := by
    calc _ ≤ dist (F.p ⊞₂ F.subgroupEquiv_3) F.subgroupEquiv_3 := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 E.S _ _
      _ = radius F.p := by rw [boxMidIdentityEq, dist_comm, distIdentity_4]
      _ = _ := (ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S _).symm
  have hkkImpl := IsGaloisTopTheory.matrixBound_105 E.S F.p F.subgroupEquiv_3
  have hSubgroupEquivEqPowLePowRight : radius F.subgroupEquiv_3 ≤ E.Z ^ N := hHst_8.trans (pow_le_pow_right₀ hZ1 (by omega))
  have hSpanUnivEqPowLePowRight : radius F.spanUniv_3 ≤ E.Z ^ N := hSpanUnivEqElim.trans (pow_le_pow_right₀ hZ1 (by omega))
  set MX := E.ℛ.fractionRingAlgebraMap ((tt / (1 + tt)) • F.polynomialMvPolynomial) F.q F.X ⊞₂
    boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap (F.normLeBoundedContinuousFunction (tt / (1 + tt))) F.q₁ (F.elimInProof_4 k) with extInProof_17
  set e := (E.Z ^ (3 * N + 2 * k + 12))⁻¹ with he
  set D := E.Z ^ N with hD
  set W := E.Z ^ (k + 6) with hW
  have he0 : 0 ≤ e := by positivity
  have hD1 : (1 : ℝ) ≤ D := one_le_pow₀ hZ1
  have hW1Impl : (1 : ℝ) ≤ W := one_le_pow₀ hZ1
  have heq : e = (D ^ 3 * W ^ 2)⁻¹ := by rw [he, hpow2]
  have ha0 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have filterInProof_54 : 0 ≤ E.g.β := E.g.hValuePos.le
  have hk : radius (E.S.polynomialIdentity F.p) ^ 2 - e ≤ conePairing (E.S.polynomialIdentity (F.p ⊞₂ F.subgroupEquiv_3)) (E.S.polynomialIdentity F.p) := by
    rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S]
    linarith
  have hα : conePairing (E.S.polynomialIdentity F.subgroupEquiv_3) (E.S.polynomialIdentity F.spanUniv_3 ⊞₂ tt • E.S.polynomialIdentity F.p) ≤ (1 + tt) * e + D * e := by
    have h1 := ArithmeticProofFramework.RadialMetricAction.matrixLeDist (E.S.polynomialIdentity F.subgroupEquiv_3) (E.S.polynomialIdentity F.spanUniv_3 ⊞₂ tt • E.S.polynomialIdentity F.p) ((1 + tt) • E.S.polynomialIdentity MX)
    rw [matrixIdentity_2] at h1
    have hAlgebraMapIdentity_26 : radius (E.S.polynomialIdentity F.subgroupEquiv_3) ≤ D := by rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S]; exact hSubgroupEquivEqPowLePowRight
    have h3 := mul_le_mul hAlgebraMapIdentity_26 hmxImpl dist_nonneg (by positivity)
    have hst' : conePairing (E.S.polynomialIdentity F.subgroupEquiv_3) (E.S.polynomialIdentity MX) ≤ e := by rw [matrixIdentity]; exact hst
    have h4 := mul_le_mul_of_nonneg_left hst' (show (0 : ℝ) ≤ ((1 + tt : ℝ≥0) : ℝ) by positivity)
    push_cast at h1 h4 ⊢
    linarith
  have hcone := SumMapToListFoldrConsTheory_2.matrixBound_243 (ξ := E.S.polynomialIdentity (F.p ⊞₂ F.subgroupEquiv_3)) (α := E.S.polynomialIdentity F.subgroupEquiv_3)
    (k := E.S.polynomialIdentity F.p) (ζ := E.S.polynomialIdentity F.spanUniv_3) hNNRealIdentity_17 he0 (by positivity : (0 : ℝ) ≤ D) hd hk hα
  rw [httImpl, hRangeEqOneLePow] at hcone
  have hRangeIoiIdentity : radius (E.S.polynomialIdentity F.spanUniv_3) ^ 2 ≤ D ^ 2 := by
    rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S]
    exact pow_le_pow_left₀ (valueNonneg _) hSpanUnivEqPowLePowRight 2
  have hq : radius (E.S.polynomialIdentity F.spanUniv_3) ^ 2 / (2 * (D ^ 2 * W)) ≤ D ^ 2 / (2 * (D ^ 2 * W)) :=
    div_le_div_of_nonneg_right hRangeIoiIdentity (by positivity)
  have hHst := SumMapToListFoldrConsTheory_2.powLeMul_55 hD1 hW1Impl
  rw [← heq] at hHst
  have hI : conePairing (E.S.polynomialIdentity F.spanUniv_3) (E.S.polynomialIdentity (F.p ⊞₂ F.subgroupEquiv_3)) ≤ radius F.spanUniv_3 ^ 2 + (E.Z ^ (k + 2))⁻¹ := by
    rw [matrixIdentity]
    linarith
  have hErrBound := SumMapToListFoldrConsTheory_2.logLeMax E k
  have hw0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have hAI := mul_le_mul_of_nonneg_left hI ha0
  have hMem_22 : 0 ≤ (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ := by positivity
  have hLogBound_62 : 0 ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by positivity
  linarith

end ArtinLSeries.LocalResolutionData

end
