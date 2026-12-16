module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ZModExpIdentity
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PowLeSqrt
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SomeAndTrue
public import P.GaloisResidueFamilies.DepthFamilyDistances.PowLeMatrix
public import P.GaloisResidueFamilies.DepthFamilyConstruction.MatrixDist
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.LocalResolutionData

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem toNNRealBound_7 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ infinitePlaceInProof k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (detEqFromCols : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q'),
      E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb →
    ∀ (r : ℕ) (t : ℝ), 0 ≤ t → t ≤ E.A → E.P ^ r ∣ q' → (r : ℝ) ≤ E.Z ^ 3 →
    ∀ (a : MeasurableBddAboveCarrier L) (k₁ : κ), E.MatrixPosCardBitsData m a q →
      E.S.b (E.ℛ.fractionRingAlgebraMap a q (X k₁)) (E.S.isUnitIffEval (t.toNNReal • entropyFiltration E.w.W (E.finrankBound r (X k₁)))) - E.g.β * (E.Z ^ k)⁻¹ ≤
          E.S.b (E.ℛ.fractionRingAlgebraMap a q (X k₁)) (E.S.isUnitIffEval (t.toNNReal • E.submoduleInProof_159 detEqFromCols (E.P ^ r) X Xb)) ∧
        -(E.g.β * (E.Z ^ k)⁻¹) ≤ E.S.b (E.ℛ.fractionRingAlgebraMap a q (X k₁)) (E.S.isUnitIffEval (t.toNNReal • E.submoduleInProof_159 detEqFromCols (E.P ^ r) X Xb)) := by
  intro infinitePlaceInProof k
  obtain ⟨k', c₁, logInProof_154⟩ := matrixBound_51 (L := L) (infinitePlaceInProof + 5) (k + 1)
  obtain ⟨c₂, sqrtLog_7⟩ := powBoundInProof_44 (L := L)
  refine ⟨max (max c₁ c₂) (infinitePlaceInProof + k + 10), ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF r t ht0Impl htA hr realInProof_42 a k₁ elimSym_2
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hMonoIdentity : E.SubringLamCondition (infinitePlaceInProof + k + 10) := hE.mono (le_max_right _ _)
  have hcR : infinitePlaceInProof + k + 10 ≤ E.matrixInProof_11 := hMonoIdentity.1
  have hZT : E.Z ^ (infinitePlaceInProof + k + 10) ≤ E.sc.T := hMonoIdentity.2.1
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hZ1 : 1 ≤ E.Z := by linarith
  have coefficientNormInProof : 1 ≤ E.sc.T := by linarith [E.sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < E.sc.T := by linarith
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have he0 : 0 < E.sc.e := E.sc.valuePos
  have inlInProof_57 : 0 < E.sc.τ := E.sc.valuePos_2
  have hc1 : 1 ≤ E.matrixInProof_11 := by omega
  have hPowIdentity_754 : ∀ j, j ≤ infinitePlaceInProof + k + 10 → E.Z ^ j ≤ E.sc.T := fun j hj =>
    (pow_le_pow_right₀ hZ1 hj).trans hZT
  have hZLePow : E.Z ≤ E.sc.T := by simpa using hPowIdentity_754 1 (by omega)
  have hε : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 3))⁻¹ := by
    have h1 : E.sc.e ≤ (E.sc.T ^ (k + 5))⁻¹ :=
      E.logBound.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
    have h2 : (E.sc.T ^ (k + 5))⁻¹ * E.sc.T ^ 2 = (E.sc.T ^ (k + 3))⁻¹ := by
      rw [show k + 5 = (k + 3) + 2 by omega, pow_add E.sc.T (k + 3) 2, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity),
        mul_one]
    have h3 : (E.sc.T ^ (k + 3))⁻¹ ≤ (E.Z ^ (k + 3))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hZ0.le hZLePow _)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 5))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (E.sc.T ^ (k + 3))⁻¹ := h2
      _ ≤ _ := h3
  have hELeMul : E.sc.e ≤ (E.Z ^ (k + 3))⁻¹ :=
    (le_mul_of_one_le_right he0.le (one_le_pow₀ coefficientNormInProof)).trans hε
  set ρ : ℝ := (E.Z ^ (k + 1))⁻¹ with hρ
  set σ : ℝ := (E.Z ^ k)⁻¹ with hσ
  have kInProof : 0 ≤ ρ := by positivity
  have hPowIdentity_825 : E.Z ^ 2 * (E.Z ^ (k + 3))⁻¹ = ρ := by
    rw [hρ, show k + 3 = (k + 1) + 2 by omega, pow_add E.Z (k + 1) 2, mul_inv]
    field_simp
  have hPowEqBy_160 : E.Z * (E.Z ^ (k + 3))⁻¹ ≤ ρ := by
    rw [← hPowIdentity_825]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have hMulEqBy_196 : 6 * ρ ≤ σ := by
    rw [hρ, hσ, pow_succ, mul_inv]
    have hi : 6 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hZ0]; linarith
    have := inv_nonneg.2 (pow_nonneg hZ0.le k)
    nlinarith
  have hCardNeZero : IsUniformLocal (fun o k => X k o) := submoduleSubmoduleHA hF.2.2.1
  have hBoundedDegreeIdentity : IsUniformLocal (X k₁) := (iffCardSubmoduleIndep.1 hCardNeZero).1 k₁
  set y := E.ℛ.fractionRingAlgebraMap a q (X k₁) with hydef
  have hy0 : y.firstMoment = 0 :=
    (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X k₁, elimSym_2.1, elimSym_2.2.1, elimSym_2.2.2.2.1, elimSym_2.2.2.2.1,
      elimSym_2.2.2.2.2, hBoundedDegreeIdentity, rfl⟩).1.1
  have hynImpl : radius y ≤ E.Z := by
    have h := sqrtLog_7 E monicInProof_35 m q a (X k₁) elimSym_2 hBoundedDegreeIdentity
    have := RadialMetricAction.valueNonneg y
    nlinarith
  have initInProof_2 := ArtinLSeries.LocalResolutionData.AndTruePowDvdPowTheory.lamMatrix E elimSym_2
  obtain ⟨hU, hpr, hG, hLocIdentity_40, hLogIdentity_20, hLogIdentity_34⟩ :=
    ArtinLSeries.RingHomSurjectiveSurjInvEqTheory.sizeZMod E detEqFromCols m q q' X Xb infinitePlaceInProof hF r hr realInProof_42 k₁
  set optionInProof_2 := ArtinLSeries.RingHomSurjectiveSurjInvEqTheory.submoduleExpIdentity_22 E detEqFromCols r X Xb k₁ with artinLSeries_85
  set V := ArtinLSeries.RingHomSurjectiveSurjInvEqTheory.zModExpIdentity E detEqFromCols r X Xb k₁ with hVdef
  obtain ⟨hMulEqE, hUV, overIndep_2⟩ := indepIff.1 hU
  obtain ⟨hMatrixIdentity_252, hMatrixIdentity_73⟩ := entropyFiltration_pair_and_orthogonal_of_indep (W := E.w.W) overIndep_2
  have hArtinLSeriesIdentity_16 := (ArtinLSeries.LamDenseIsDenseLamData.matrixIdentity_247 E.S hU).2
  set G := E.submoduleInProof_159 detEqFromCols (E.P ^ r) X Xb with hGdef
  have hGIdentity_6 : G = entropyFiltration E.w.W optionInProof_2 ⊞₂ entropyFiltration E.w.W V := hG.symm.trans hMatrixIdentity_252
  have hNormIdentityIdentity_4 : (entropyFiltration E.w.W optionInProof_2).firstMoment = 0 := (E.w.W.normIdentity (setoidKer hMulEqE.1)).1
  have hNormIdentityIdentity_3 : (entropyFiltration E.w.W V).firstMoment = 0 := (E.w.W.normIdentity (setoidKer hUV.1)).1
  have monicInProof_33 : G.firstMoment = 0 := by rw [← hG]; exact (E.w.W.normIdentity (setoidKer hU.1)).1
  have hFinrankBoundEqNormIdentity : (entropyFiltration E.w.W (E.finrankBound r (X k₁))).firstMoment = 0 := (E.w.W.normIdentity (setoidKer hLocIdentity_40)).1
  have hLogEqLogNatCastNonneg_9 : 0 ≤ Real.log (Fintype.card (expIdentity E.w.D (E.P ^ r))) := Real.log_natCast_nonneg _
  have hExpIdentityIdentity_6 : 0 ≤ Real.log (Fintype.card ((κ → expIdentity E.w.D q) × ({b : ι // b ≠ detEqFromCols k₁} → expIdentity E.w.D (E.P ^ r)))) :=
    Real.log_natCast_nonneg _
  have hsum : Real.log (Fintype.card (expIdentity E.w.D (E.P ^ r))) +
      Real.log (Fintype.card ((κ → expIdentity E.w.D q) × ({b : ι // b ≠ detEqFromCols k₁} → expIdentity E.w.D (E.P ^ r)))) ≤
        E.sc.T := by
    have a1 : E.Z ^ 4 ≤ E.Z ^ (infinitePlaceInProof + 4) := pow_le_pow_right₀ hZ1 (by omega)
    have a3 : (3 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have a2 : 3 * E.Z ^ (infinitePlaceInProof + 4) ≤ E.Z ^ (infinitePlaceInProof + 6) := by
      rw [show infinitePlaceInProof + 6 = (infinitePlaceInProof + 4) + 2 by omega, pow_add E.Z (infinitePlaceInProof + 4) 2]
      have := mul_le_mul_of_nonneg_left a3 (pow_pos hZ0 (infinitePlaceInProof + 4)).le
      linarith
    linarith [hPowIdentity_754 (infinitePlaceInProof + 6) (by omega)]
  have hTT : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
  have hHV : H V ≤ E.sc.T ^ 2 := by rw [IsUniformLocal.H hUV]; linarith
  have hHp : H (pairVariables optionInProof_2 V) ≤ E.sc.T ^ 2 := by
    rw [IsUniformLocal.H hU, Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    linarith
  have hLogIdentity_231 : Real.log (Fintype.card (expIdentity E.w.D (E.P ^ r))) ≤ E.sc.T ^ 2 := by linarith
  have hIntermediateFieldIdentity : -(E.sc.e * E.sc.T ^ 2) ≤ conePairing y (entropyFiltration E.w.W V) :=
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.mulLeMatrix E.ℛ hc1 initInProof_2 elimSym_2.2.2.2.2 hBoundedDegreeIdentity hUV.1 hHV
  have hPG : -(E.sc.e * E.sc.T ^ 2) ≤ conePairing y G := by
    rw [← hG]; exact ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.mulLeMatrix E.ℛ hc1 initInProof_2 elimSym_2.2.2.2.2 hBoundedDegreeIdentity hU.1 hHp
  set matrixGt_3 : ℝ≥0 := t.toNNReal with hNormEqLtOfLeOfLt
  have hMatrixGtEqCoeToNNReal : (matrixGt_3 : ℝ) = t := Real.coe_toNNReal t ht0Impl
  have hMvPolynomialIdentity_6 : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := by
    unfold LocalResolutionData.A
    rw [Real.coe_toNNReal _ (by positivity)]
  have hEquivEqMul : t ≤ E.g.β * E.Z := by rw [← hMvPolynomialIdentity_6]; exact htA
  have hMatrixGtEqMulIdentity : (matrixGt_3 • G).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, monicInProof_33, mul_zero]
  have hbnImpl : conePairing y.shiftByNegFirstMoment (matrixGt_3 • G).shiftByNegFirstMoment ≤ E.S.b y (E.S.isUnitIffEval (matrixGt_3 • G)) :=
    (ArithmeticProofFramework.GeometryPlace.matrixEqDist E.S.surjectiveIffValuation y (matrixGt_3 • G)).1
  rw [ZeroFreeHalfPlane.xIdentity_3 hy0, ZeroFreeHalfPlane.xIdentity_3 hMatrixGtEqMulIdentity, RadialMetricAction.matrixIdentity_2, hMatrixGtEqCoeToNNReal] at hbnImpl
  have hlowImpl : -(E.g.β * ρ) ≤ t * conePairing y G := by
    have e1 : -(t * (E.sc.e * E.sc.T ^ 2)) ≤ t * conePairing y G := by
      have := mul_le_mul_of_nonneg_left hPG ht0Impl
      linarith
    have e2 : t * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ :=
      mul_le_mul hEquivEqMul hε (by positivity) (by positivity)
    have e3Impl : E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ ≤ E.g.β * ρ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hPowEqBy_160 filterInProof_54.le
    linarith
  have hMulEqMulLeMulOfNonnegLeft_3 : E.g.β * ρ ≤ E.g.β * σ := mul_le_mul_of_nonneg_left (by linarith) filterInProof_54.le
  refine ⟨?_, by linarith⟩
  have hdist : dist (entropyFiltration E.w.W (E.finrankBound r (X k₁))) (entropyFiltration E.w.W optionInProof_2) ≤ 4 * E.sc.e :=
    (ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.HZSqrtPosTheory.distLeSqrt_7 E.w E.sc hLocIdentity_40 hMulEqE.1 hpr (by nlinarith) hLogIdentity_231).trans
      (div_le_self (by positivity) (Real.one_le_sqrt.2 coefficientNormInProof))
  have hm1 : (matrixGt_3 • entropyFiltration E.w.W (E.finrankBound r (X k₁))).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hFinrankBoundEqNormIdentity, mul_zero]
  have hm2Impl : (matrixGt_3 • entropyFiltration E.w.W optionInProof_2).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hNormIdentityIdentity_4, mul_zero]
  have hbF := ZeroFreeHalfPlane.distHy E.S.surjectiveIffValuation hy0 hy0 hm1 hm2Impl
  rw [dist_self, zero_mul, add_zero, RadialMetricAction.distIdentity, hMatrixGtEqCoeToNNReal] at hbF
  have hF1Impl : radius y * (t * dist (entropyFiltration E.w.W (E.finrankBound r (X k₁))) (entropyFiltration E.w.W optionInProof_2)) ≤
      E.Z * (E.g.β * E.Z * (4 * E.sc.e)) :=
    mul_le_mul hynImpl (mul_le_mul hEquivEqMul hdist dist_nonneg (by positivity)) (by positivity) hZ0.le
  have hMap_2 : E.Z * (E.g.β * E.Z * (4 * E.sc.e)) ≤ 4 * (E.g.β * ρ) := by
    have : E.Z * (E.g.β * E.Z * (4 * E.sc.e)) = 4 * E.g.β * (E.Z ^ 2 * E.sc.e) := by ring
    rw [this, ← hPowIdentity_825, mul_assoc 4]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ filterInProof_54.le
    exact mul_le_mul_of_nonneg_left hELeMul (by positivity)
  have hToRealEqENNReal : (0 : ℝ≥0) < E.A := by
    rw [← NNReal.coe_pos, hMvPolynomialIdentity_6]; positivity
  set t' : ℝ≥0 := matrixGt_3 / E.A with hboundInProof_2
  have hMulEqMatrixGt : E.A * t' = matrixGt_3 := mul_div_cancel₀ matrixGt_3 hToRealEqENNReal.ne'
  have hByIdentity_33 : t' ≤ 1 := by
    rw [hboundInProof_2, div_le_one hToRealEqENNReal, hNormEqLtOfLeOfLt]
    exact Real.toNNReal_le_iff_le_coe.2 htA
  have hsmImpl : ∀ x : E.w.W.M.F, E.A • (t' • x) = matrixGt_3 • x := fun x => by rw [smul_smul, hMulEqMatrixGt]
  have hMulEqNNReal_2 : ((E.A : ℝ≥0) : ℝ) * (t' : ℝ) = t := by rw [← NNReal.coe_mul, hMulEqMatrixGt, hMatrixGtEqCoeToNNReal]
  have hu0 : (t' • entropyFiltration E.w.W optionInProof_2).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hNormIdentityIdentity_4, mul_zero]
  have hw0 : (t' • entropyFiltration E.w.W V).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hNormIdentityIdentity_3, mul_zero]
  have hPowEqLeTrans_11 : E.Z ≤ E.Z ^ (infinitePlaceInProof + 5) := le_self_pow₀ hZ1 (by omega)
  have hNLtE : radius (entropyFiltration E.w.W optionInProof_2) ≤ E.Z ^ (infinitePlaceInProof + 5) := by
    have h := powEqLog E optionInProof_2 hMulEqE
    have h2 : radius (entropyFiltration E.w.W optionInProof_2) ^ 2 ≤ (E.Z ^ 2) ^ 2 := by rw [h]; nlinarith [hLogIdentity_20]
    have h3 := (pow_le_pow_iff_left₀ (RadialMetricAction.valueNonneg _) (by positivity) two_ne_zero).1 h2
    exact h3.trans (pow_le_pow_right₀ hZ1 (by omega))
  have hSupportIdentity_3 : radius (entropyFiltration E.w.W V) ≤ E.Z ^ (infinitePlaceInProof + 5) := by
    have h := powEqLog E V hUV
    have a1 : 2 * E.Z ^ (infinitePlaceInProof + 4) ≤ (E.Z ^ (infinitePlaceInProof + 5)) ^ 2 := by
      rw [← pow_mul]
      calc 2 * E.Z ^ (infinitePlaceInProof + 4) ≤ E.Z * E.Z ^ (infinitePlaceInProof + 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = E.Z ^ (infinitePlaceInProof + 5) := by ring
        _ ≤ E.Z ^ ((infinitePlaceInProof + 5) * 2) := pow_le_pow_right₀ hZ1 (by omega)
    have h2 : radius (entropyFiltration E.w.W V) ^ 2 ≤ (E.Z ^ (infinitePlaceInProof + 5)) ^ 2 := by rw [h]; linarith
    exact (pow_le_pow_iff_left₀ (RadialMetricAction.valueNonneg _) (by positivity) two_ne_zero).1 h2
  have hunImpl : radius (t' • entropyFiltration E.w.W optionInProof_2) ≤ E.Z ^ (infinitePlaceInProof + 5) := by
    rw [RadialMetricAction.valuationIdentity_3]
    exact (mul_le_of_le_one_left (RadialMetricAction.valueNonneg _) hByIdentity_33).trans hNLtE
  have hwn : radius (t' • entropyFiltration E.w.W V) ≤ E.Z ^ (infinitePlaceInProof + 5) := by
    rw [RadialMetricAction.valuationIdentity_3]
    exact (mul_le_of_le_one_left (RadialMetricAction.valueNonneg _) hByIdentity_33).trans hSupportIdentity_3
  have hred : conePairing (E.S.polynomialIdentity (t' • entropyFiltration E.w.W optionInProof_2)) (E.S.polynomialIdentity (t' • entropyFiltration E.w.W V)) -
      conePairing (t' • entropyFiltration E.w.W optionInProof_2) (t' • entropyFiltration E.w.W V) ≤ (E.Z ^ k')⁻¹ := by
    have e1 : E.S.polynomialIdentity (t' • entropyFiltration E.w.W optionInProof_2) = t' • E.S.repEqZero optionInProof_2 := ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity _ _ _
    have e2 : E.S.polynomialIdentity (t' • entropyFiltration E.w.W V) = t' • E.S.repEqZero V := ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity _ _ _
    rw [e1, e2, RadialMetricAction.matrixIdentity_9, RadialMetricAction.matrixIdentity_9, hArtinLSeriesIdentity_16, hMatrixIdentity_73]
    simp only [mul_zero, sub_self]
    positivity
  have hR := logInProof_154 E hCoeffMemExpBound y (t' • entropyFiltration E.w.W optionInProof_2) (t' • entropyFiltration E.w.W V) hy0 hu0 hw0 (hynImpl.trans hPowEqLeTrans_11) hunImpl hwn hred
  rw [← RadialMetricAction.boxIdentity, hsmImpl, hsmImpl, ← hGIdentity_6, RadialMetricAction.matrixIdentity_2, ← mul_assoc, hMulEqNNReal_2] at hR
  have hMatrixEqBy_38 : -(E.g.β * ρ) ≤ t * conePairing y (entropyFiltration E.w.W V) := by
    have e1 : -(t * (E.sc.e * E.sc.T ^ 2)) ≤ t * conePairing y (entropyFiltration E.w.W V) := by
      have := mul_le_mul_of_nonneg_left hIntermediateFieldIdentity ht0Impl
      linarith
    have e2 : t * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ :=
      mul_le_mul hEquivEqMul hε (by positivity) (by positivity)
    have e3Impl : E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ ≤ E.g.β * ρ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hPowEqBy_160 filterInProof_54.le
    linarith
  have h6Impl : 6 * (E.g.β * ρ) ≤ E.g.β * σ := by
    have := mul_le_mul_of_nonneg_left hMulEqBy_196 filterInProof_54.le
    linarith
  have hCastRingHomIdentity_2 := (abs_sub_le_iff.1 hbF).1
  linarith

end ArtinLSeries.LocalResolutionData

end
