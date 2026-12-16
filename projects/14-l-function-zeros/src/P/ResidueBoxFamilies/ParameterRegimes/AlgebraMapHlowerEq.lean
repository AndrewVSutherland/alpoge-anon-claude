module
public import P.ResidueBoxFamilies.ParameterRegimes.AlgebraMapMatrixSqrtData2
public import P.ResidueBoxFamilies.ParameterRegimes.ACondition
public import P.ResidueBoxFamilies.OrderReduction.NeZeroMatrixCondition
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FilterExpCondition
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory

theorem mvPolynomialInProof_2.existsMvPolynomial_19 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε : ℝ} (hq : q = q')
    (s : mvPolynomialInProof_2 w sc h η P q D R o ε) :
    ∃ s' : mvPolynomialInProof_2 w sc h η P q' D R o ε, ∀ (p : σ → ℕ → ℝ → ℝ≥0) (lo U δ : ℝ),
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc p s.y lo U δ → ResidueFamilyEstimates.AlgebraMapCondition_2 sc p s'.y lo U δ := by
  subst hq
  exact ⟨s, fun _ _ _ _ h => h⟩

theorem algebraMapHlowerEq (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) (hL : NeZeroMatrixCondition hH) : ArtinLSeriesCondition_11 := by
  obtain ⟨algebraMapInProof, hlowerEq⟩ := lamGe_2 hH hL
  obtain ⟨matrixInProof_11, hAlgebraMapMemO⟩ := existsLog_2
  obtain ⟨cS, hSc⟩ := evalIffEqMove
  intro c₁
  obtain ⟨c₂, c, hnum⟩ := sumLeRange_3 algebraMapInProof matrixInProof_11 cS (max c₁ (4 * algebraMapInProof + 20)) (le_max_right _ _)
  refine ⟨max c₂ c₁, c, ?_⟩
  intro Θ hΘ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc hm hIcoInclusion hf hee he0 hG hMatrixBound hRangeFilterMembership hme hρ hE0 hE hε
    hONonneg_2 ho hq hzcImpl hlo hLogEqBy_11 hU hδ hU2Impl hLogIdentity_96 hLogBound_56 hsup hCardEqMono hM S
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hG' : Θ ^ c₂ ≤ 2 ^ G := (Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (le_max_left _ _)).trans hG
  have hPowEqRpowLeRpowOfExponentLe : ε ≤ Θ ^ (-c₁) := hε.trans (Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (neg_le_neg (le_max_right _ _)))
  have hε' : ε ≤ Θ ^ (-c₂) := hε.trans (Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (neg_le_neg (le_max_left _ _)))
  have hc₁ : Θ ^ (-(max c₁ (4 * algebraMapInProof + 20))) ≤ Θ ^ (-c₁) :=
    Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (neg_le_neg (le_max_left _ _))
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hCardEqMono.subfieldIdentity_2.1
  have listHeightLog : 0 ≤ h := by
    have h1 : (0 : ℝ) ≤ sc.T ^ c := by positivity
    exact h1.trans hCardEqMono.maxBound
  have hM0Impl : (0 : ℝ) ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1))) := Real.sqrt_nonneg _
  have ho₁ : 0 ≤ o₁ sc := by unfold o₁ ResidueFamilyEstimates.oneInProof; positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  ·
    have hMEqSubtype : ∀ α : Λ × Fin (0 + 1), e' α.2 = e α.2 := fun α => by
      rw [Fin.fin_one_eq_zero α.2]; exact he0
    have hq' : (artinLSeries_13 0 e : Λ × Fin (0 + 1) → ℕ) = artinLSeries_13 0 e' := funext fun α => by simp only [artinLSeries_13, hMEqSubtype α]
    obtain ⟨intermediateFieldEqSubmodule, hMvPolynomialHq⟩ := mvPolynomialInProof_2.existsMvPolynomial_19 hq' S
    have hD : matrixMatrix_3 h η 0 f e E ≤ matrixMatrix_3 h η 0 f e' (E + 1 / Θ) := by
      unfold matrixMatrix_3
      simp only [hMEqSubtype]
      have : 0 ≤ h * (Fintype.card (Λ × Fin (0 + 1)) : ℝ) * (1 / Θ) := by positivity
      nlinarith
    obtain ⟨leSupLeftLeRflMem, hy2⟩ := mvPolynomialInProof_2.mono (D' := matrixMatrix_3 h η 0 f e' (E + 1 / Θ))
      (R' := Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (0 + 1)))) (o' := 2 * o + sc.T⁻¹) (ε' := Θ ^ (-c₁)) hD
      (mul_le_mul_of_nonneg_right (hρ.trans (le_self_pow₀ hOneStrictBound_2 (by norm_num))) hM0Impl) (by have := inv_nonneg.mpr hT0Impl.le; linarith)
      hPowEqRpowLeRpowOfExponentLe intermediateFieldEqSubmodule
    refine ⟨leSupLeftLeRflMem, fun hAlgebraMapIffValuation => ?_⟩
    rw [hy2]
    refine artinLSeriesAct (by have : (0 : ℝ) ≤ Θ ^ 3 := (by positivity); linarith) ?_ (hMvPolynomialHq _ _ _ _ hAlgebraMapIffValuation)
    have : 0 ≤ Θ ^ 6 * (o + o₁ sc + Real.sqrt η) := by positivity
    linarith
  set ε₀ := max ε 0 with hε₀
  have hPowEqMaxLe : ε₀ ≤ Θ ^ (-c₂) := max_le hε' (Real.rpow_nonneg hFrameIdentity_4.le _)
  have hyp : SqrtData c₂ c Θ w sc h η m f e e' G E ρ o ε₀ lo U δ zc :=
    ⟨hΘ, hm, hIcoInclusion, hf, hee, he0, hG', hMatrixBound, hRangeFilterMembership, hme, hρ, hE0, hE, hPowEqMaxLe, hONonneg_2, ho, hq, hzcImpl, hlo, hLogEqBy_11, hU, hδ,
      hU2Impl, hLogIdentity_96, hLogBound_56, hsup, hCardEqMono, hM⟩
  set e'' : ℕ → ℕ := fun s => if s ≤ m then e' s else e s with he''
  obtain ⟨L, hBallMembership, hV, hF, hsum⟩ := depEqSum_2 (m := m) (G := G) (e := e) (e' := e'')
    (fun s hs => by simp only [he'', if_pos hs]; exact hee s hs)
    (by simp only [he'', if_pos (Nat.zero_le m)]; exact he0)
    (fun s hs => by simp only [he'', if_neg (show ¬ s ≤ m by omega)])
    (fun s hs => hMatrixBound s hs)
  have hEEqHe : ∀ s ≤ m, e'' s = e' s := fun s hs => by simp only [he'', if_pos hs]
  have hsum' : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) := by
    refine hsum.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hEEqHe s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  have N := hnum hm1 hyp hBallMembership hsum'
  have zetaInProof_5 := hlowerEq N.algebraMapMinSqrt
  have stInProof := hAlgebraMapMemO (ceilInProof_2 := o + sc.T⁻¹ / 4) N.matrixLog_7
  obtain ⟨hK1, hK2, subgroupInProof_124, extInProof_14, hAnalyticAtEqFunProp, hScInProof_4, hSumIdentityEqLeCeil, hPowEqLeSelfPow_23, hPowEqLeSelfPow_26, hNormNonneg, hValueNonneg_178, hEquivBound_3⟩ := N.valueNonneg_128
  have hMatrixIdentity_46 : matrixInProof_119 (1 : ℝ≥0) (matrixInProof_106 m f) = matrixInProof_106 m f := by
    funext α j k; simp [matrixInProof_119]
  obtain ⟨hMvPolynomial_51, hSubtypeDistinct_2⟩ := mvPolynomialInProof_2.existsMvPolynomial hMatrixIdentity_46.symm S
  obtain ⟨submoduleMembership_49, hy0⟩ := mvPolynomialInProof_2.mono (D' := matrixMatrix_3 h η m f e E) (R' := ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))))
    (o' := o) (ε' := ε₀) le_rfl le_rfl le_rfl (le_max_left _ _) hMvPolynomial_51
  have hsumeq : ∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * (((L.foldl depInProof_6 e s : ℕ) : ℝ) - e s) =
      ∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * ((e' s : ℝ) - e s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hF, hEEqHe s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  have hAddLeFoldl : ∀ α ≤ m, ((e 0 : ℝ) - 1) + 1 ≤ e α ∧ ((L.foldl depInProof_6 e α : ℕ) : ℝ) + 2 ≤ Θ + 2 := by
    intro α hα
    rw [hF, hEEqHe α hα]
    exact N.logBound α hα
  obtain ⟨intermediateFieldEqSubmodule, hMvPolynomialHq⟩ := existsStFoldl zetaInProof_5 stInProof N.valueNonneg_58 N.hValuePos_2 N.hG N.aevalIffSumAlgEquiv hBallMembership hV hAddLeFoldl
    (A := 1) (by rw [NNReal.coe_one]; exact N.bMembership) le_rfl N.valueNonneg_4 (by rw [hsumeq]; exact N.hMatrixMatrixMemRange)
    N.sqrtCard_2 hONonneg_2 N.hSumBound_2 (le_max_right _ _) N.sumAlgebraMap hK1 hK2 hAnalyticAtEqFunProp hScInProof_4 hSumIdentityEqLeCeil hPowEqLeSelfPow_23 subgroupInProof_124 extInProof_14 le_rfl N.logAlgebraMap
    hPowEqLeSelfPow_26 hNormNonneg hValueNonneg_178 hEquivBound_3 submoduleMembership_49
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, A = 1 - 2 * (L.sum : ℝ≥0) * toNNRealAlgebraMap Θ := ⟨_, rfl⟩
  have hAr : (A : ℝ) = 1 - 2 * L.sum * (toNNRealAlgebraMap Θ : ℝ) := by rw [hA]; exact_mod_cast N.hSumIdentity_2
  have hA0Impl : 0 < (A : ℝ) := by rw [hAr]; linarith [N.bMembership]
  have hADistinct_2 : A ≠ 0 := by intro h0; rw [h0] at hA0Impl; simp at hA0Impl
  set κ : ℝ≥0 := A⁻¹ with hκ
  have hMulEqInvMulCancel_2 : κ * A = 1 := by rw [hκ]; exact inv_mul_cancel₀ hADistinct_2
  have hIdealIdentity_9 : (κ : ℝ) * (1 - 2 * L.sum * toNNRealAlgebraMap Θ) = 1 := by rw [← hAr]; exact_mod_cast hMulEqInvMulCancel_2
  obtain ⟨hIntermediateFieldEqTop_4, -, hSubmoduleZModArrGt_2, mvPolynomialLam, submoduleZMod_10, arrGt, hInjectiveEvalIdentity, fU, hSubmoduleZModArrGt⟩ := N.hSumIdentity κ hIdealIdentity_9
  have finiteIndexInProof_17 : matrixInProof_119 κ (matrixInProof_119 (1 - 2 * (L.sum : ℝ≥0) * toNNRealAlgebraMap Θ) (matrixInProof_106 m f)) = matrixInProof_106 m f := by
    funext α j k; simp only [matrixInProof_119]; rw [← mul_assoc, ← hA, hMulEqInvMulCancel_2, one_mul]
  have hq1Impl : ∀ α : Λ × Fin (m + 1), artinLSeries_13 m (L.foldl depInProof_6 e) α = artinLSeries_13 m e' α := by
    intro α; simp only [artinLSeries_13, hF]; rw [hEEqHe α.2 (Nat.lt_succ_iff.mp α.2.isLt)]
  have logInProof_150 : ∀ α : Λ × Fin (m + 1), Real.log (artinLSeries_13 m (L.foldl depInProof_6 e) α) = Real.log (2 ^ e' α.2) := by
    intro α; rw [hq1Impl]; simp [artinLSeries_13]
  have hCardBound_13 : (κ : ℝ) ≤ 2 := by
    have h1 : (κ : ℝ) * (1 / 2) ≤ (κ : ℝ) * (1 - 2 * L.sum * toNNRealAlgebraMap Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [N.bMembership]) κ.coe_nonneg
    linarith
  have hPowEqBy_213 : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hLamEqZeroLe : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    have h3 : (3 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      have h3Impl : (3 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
      rw [← hLamEqZeroLe] at h3Impl
      exact h3Impl.trans (Real.rpow_le_rpow (by positivity) hCardEqMono.subfieldIdentity_2.1 (by norm_num))
    linarith
  have hU₁ : U - (L.sum * (Real.log (matrixValuationSubring algebraMapInProof Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U := by
    have : 0 ≤ (L.sum : ℝ) * (Real.log (matrixValuationSubring algebraMapInProof Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T) := by
      positivity
    linarith
  obtain ⟨leSupLeftLeRflMem, -, hLogInProof_15⟩ := hSc (k₀ := 0) (k₁ := logInProof_3 η) (lo := lo)
    (U := U - (L.sum * (Real.log (matrixValuationSubring algebraMapInProof Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)))
    (zc := zc) (z := (Θ + 2) * Real.log 2 + 1) (S := (h * sc.T) ^ 3) (S₁ := sc.T ^ 2) (realInProof_39 := (sc.T ^ 2)⁻¹) κ
    hCardEqMono.subfieldIdentity_2 hSubmoduleZModArrGt_2 (NumberFieldFinrankCondition_9.mono (by linarith) hsup) N.hSumGeMatrix
    (fun α => by rw [logInProof_150]; exact N.hZcLeLog _ (Nat.lt_succ_iff.mp α.2.isLt))
    (fun α => by rw [logInProof_150]; exact N.castIdentity _ (Nat.lt_succ_iff.mp α.2.isLt))
    N.algebraMapMinSqrt.hOneLeZ N.algebraMapMinSqrt.mulLeDim N.algebraMapMinSqrt.rat (N.sqrtCard_2.trans N.algebraMapMinSqrt.hLe_42) N.algebraMapMinSqrt.hCardBound_11
    (by simpa only [hsumeq] using N.divisorsImageMatrix) (fun α => by rw [logInProof_150]; exact N.hLogBound_2 _ (Nat.lt_succ_iff.mp α.2.isLt)) N.hLogBound_31 hLogBound_56
    (by linarith [hyp.monotoneLe]) (fun α => by rw [finiteIndexInProof_17]; exact N.matrixLog_8 α) hIntermediateFieldEqTop_4 hPowEqBy_213 Fintype.card_pos intermediateFieldEqSubmodule
  obtain ⟨elimEncodeBound, hy3Impl⟩ := mvPolynomialInProof_2.existsMvPolynomial finiteIndexInProof_17 leSupLeftLeRflMem
  obtain ⟨sliceInProof_19, hMvPolynomialArtinLSeries⟩ := mvPolynomialInProof_2.existsMvPolynomial_19 (q' := artinLSeries_13 m e') (funext hq1Impl) elimEncodeBound
  obtain ⟨hMvPolynomialMono, hPowEqOneLePow_16⟩ := mvPolynomialInProof_2.mono (D' := matrixMatrix_3 h η m f e' (E + 1 / Θ))
    (R' := Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)))) (o' := 2 * o + sc.T⁻¹) (ε' := Θ ^ (-c₁))
    (by simpa only [hsumeq] using mvPolynomialLam) submoduleZMod_10 arrGt (hInjectiveEvalIdentity.trans hc₁) sliceInProof_19
  refine ⟨hMvPolynomialMono, fun hAlgebraMapIffValuation => ?_⟩
  have h0 : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 1 (matrixInProof_106 m f))) submoduleMembership_49.y lo U δ := by
    rw [hy0, hSubtypeDistinct_2, hMatrixIdentity_46]; exact hAlgebraMapIffValuation
  have h1 := hMvPolynomialHq δ h0
  have h2 := hLogInProof_15 _ h1
  rw [← hy3Impl, finiteIndexInProof_17] at h2
  have h4 := hMvPolynomialArtinLSeries _ _ _ _ h2
  rw [← hPowEqOneLePow_16] at h4
  exact artinLSeriesAct fU (hSubmoduleZModArrGt δ hδ) h4

end ArtinLSeries.FilterExpCondition
