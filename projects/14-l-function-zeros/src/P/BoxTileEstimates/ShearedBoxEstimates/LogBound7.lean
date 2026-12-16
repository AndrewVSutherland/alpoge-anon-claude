module

public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModLeErr
public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox

public import P.BoxTileEstimates.ShearedBoxEstimates.Swap
public import P.BoxTileEstimates.ShearedBoxEstimates.LogBound8
public import P.BoxTileEstimates.ShearedBoxEstimates.OnePointZMod
public import P.BoxTileEstimates.ShearedBoxEstimates.DivisorsImageLePow
public import P.BoxTileEstimates.ShearedBoxEstimates.AddLeLog
public import P.BoxTileEstimates.ShearedBoxEstimates.MeasureTheoryBigOperators
public import P.BoxTileEstimates.ShearedBoxEstimates.PowIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.SubmoduleSystemSubCondition

set_option maxHeartbeats 800000 in
theorem logBound_463 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData → ArtinLSeriesCondition_2 e N 1 CoprimeSupportSupMatrixToEData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : BinaryForms.Data w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = zMod_9 (ν u)) → (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = BinaryForms.roundedTruncation R (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z))) →
      D.g (Fin.last k) = BinaryForms.toZeroMatrix OnePoint.infty →
      D.z (Fin.last k) = BinaryForms.roundedTruncation R (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂
        hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')) →
      k * σ' * rangeIoi_4 sc.n st + hi * rangeIoiInr_2 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))) := by
  obtain ⟨countablePolynomial, hP⟩ := CardInsertEqIteEiTheory.existsNeZeroInjective_3 hS (c₁ + 8)
  obtain ⟨cS, hSEqRange⟩ := LastCasesCardLeTheory.swap hS (c₁ + 8)
  obtain ⟨cN, hN⟩ := IntegralIccEqIntegralIocSetTheory_2.logBound_403 hS
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := DivInvEqMulInvLeOneOfOneLeTheory.neZeroLeRationalPoint_2 hS (c₁ + 8)
  refine ⟨countablePolynomial + cS + cN + isAdicCompleteIdeal_2 + 3 * c₁ + 1000, ?_⟩
  intro c hc w sc g isLtInProof_6 hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6
    hHconst_2 J k ν hν hk3 hkT realInProof_57 σ' hσ1 realInProof_65 hMulLeCard hΛ R hR1 ofComplexInProof_7 hR2Impl B' Z hU s realInProof_43 zMod_271 D hCastSuccIdentity hRMembership hDz lastCasesInProof_2 lastCasesInProof_3
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  set t : ℝ := (sc.T ^ (c₁ + 8))⁻¹ with htdef
  have ht0Impl : 0 < t := by rw [htdef]; exact inv_pos.mpr (pow_pos hT0Impl _)
  have hderivPowAt : (100 : ℝ) ≤ sc.T ^ (c₁ + 8) := hTBound_2.trans (le_self_pow₀ coefficientNormInProof (by omega))
  have hLeTransIdentity_19 : t ≤ 1 / 100 := by
    rw [htdef, one_div]; exact inv_anti₀ (by norm_num) hderivPowAt
  have htc : (sc.T ^ c₁)⁻¹ = sc.T ^ 8 * t := by
    rw [htdef, pow_add]; field_simp
  have hMaxIdentity : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hExpEqBy_9 : (k : ℝ) ≤ sc.T := hkT.trans hMaxIdentity
  have hAddEqHk : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hOneLeLo : 1 ≤ lo := hEquivMapDomain.trans realInProof_65
  have hLeTransIdentity_25 : (1 : ℝ) ≤ hi := hOneLeLo.trans hlh
  have algebraMapInProof_146 : (0 : ℝ) ≤ σ' := by linarith
  have hsh : (σ' : ℝ) + hi ≤ k * σ' := by
    have := mul_le_mul_of_nonneg_right hAddEqHk algebraMapInProof_146
    linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans hMaxIdentity
  obtain ⟨P0, hP0⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have hPowEqPowLtOne : (7 : ℝ) ≤ sc.Y :=
    (by exact_mod_cast sc.ω.naturalInProof P0 hP0 : (7 : ℝ) ≤ ((P0 : ℕ) : ℝ)).trans (sc.existsComputableEffectiveCase P0 hP0).2
  have hLogBound_41 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hPowEqPowLtOne
  have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hLogBound_39 : (sc.n : ℝ) ≤ sc.T := by
    have := mul_le_mul_of_nonneg_left hLogBound_41 hn0Impl
    linarith [sc.hLogLeT]
  have hMulLeT : (m : ℝ) ≤ sc.T := (by exact_mod_cast hC.depth : (m : ℝ) ≤ sc.n).trans hLogBound_39
  have hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T := fun α => (hC.hLogBound_3 α).trans (by linarith)
  obtain ⟨D', hg', hR', hfin', hAbsNormEqZeroIff, valuationAlgebraMap_5, hHgHR, homogeneousComponentMemMove⟩ :=
    hSEqRange c (by omega) w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC J ν hkT realInProof_57 σ' hσ1 hi (realInProof_65.trans hlh) hMulLeCard R hR1 ofComplexInProof_7
      hR2Impl B' Z hU D hRMembership hDz lastCasesInProof_3
  have cardInProof_125 := hN c (by omega) w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh hOneLeLo sc.T hMulLeT hLogLePow_11 J
  have hLogBound_64 := hN c (by omega) w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh hOneLeLo Θ hMBound_6 hHconst_2 J
  set Y := (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o)) with hAlgebraMapEqAeval
  have expInProof_148 : 4 * (Fintype.card σ : ℝ) * (m + sc.T + 1) ≤ (4 * sc.T) ^ 2 := by
    have a : (Fintype.card σ : ℝ) * (m + sc.T + 1) ≤ sc.T * (3 * sc.T) :=
      mul_le_mul hcard (by linarith) (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) (by linarith)
    have b : (4 * sc.T) ^ 2 = 16 * (sc.T * sc.T) := by ring
    have c' : 0 ≤ sc.T * sc.T := mul_nonneg hT0Impl.le hT0Impl.le
    linarith
  have logInProof_151 : radius Y ≤ 4 * sc.T :=
    PowEqZeroIffSqrtNonnegTheory.xLeSqrt (valueNonneg _) (by linarith) ((cardInProof_125 s realInProof_43 B' Z hU).1.trans expInProof_148)
  have hHBound : ∀ u : Fin k, radius ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z)) ≤ 4 * sc.T := fun u =>
    PowEqZeroIffSqrtNonnegTheory.xLeSqrt (valueNonneg _) (by linarith) ((cardInProof_125 (ν u) (realInProof_57 u) B' Z hU).2.1.trans expInProof_148)
  have hAddBound_16 : radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂ entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')) ≤ 4 * sc.T :=
    PowEqZeroIffSqrtNonnegTheory.xLeSqrt (valueNonneg _) (by linarith) ((cardInProof_125 s realInProof_43 B' Z hU).2.2.trans expInProof_148)
  set η : ℝ := ((σ' : ℝ) + hi) * t + 4 with antidiagonalTupleInProof_5
  set subringInProof_16 : ℝ := η + 4 * ((σ' : ℝ) + hi) * sc.T with subringInProof_526
  have hAddNonneg : (0 : ℝ) ≤ (σ' : ℝ) + hi := by linarith
  have hValueNonneg_21 : 0 ≤ η := by rw [antidiagonalTupleInProof_5]; have := mul_nonneg hAddNonneg ht0Impl.le; linarith
  have ht1Impl : t ≤ 1 := hLeTransIdentity_19.trans (by norm_num)
  have hLe_61 : η ≤ 5 * ((σ' : ℝ) + hi) := by
    have := mul_le_mul_of_nonneg_left ht1Impl hAddNonneg
    rw [antidiagonalTupleInProof_5]; linarith
  have hSubringEqBy_3 : subringInProof_16 ≤ 10 * ((σ' : ℝ) + hi) * sc.T := by
    have := mul_le_mul_of_nonneg_left coefficientNormInProof hAddNonneg
    rw [subringInProof_526]; linarith
  have hDistIdentity_7 : ∀ u : Fin k, dist (D'.z u.castSucc) (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z)) ≤ η := fun u =>
    (valuationAlgebraMap_5 u).trans (by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ hi) ht0Impl.le
      rw [antidiagonalTupleInProof_5]; linarith)
  have hDistEqTran : dist (D'.z (Fin.last k)) (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂ hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')) ≤ η := hHgHR.trans (by
    have := mul_nonneg algebraMapInProof_146 ht0Impl.le
    rw [antidiagonalTupleInProof_5]; linarith)
  have insertOnePoint : ∀ u, radius (D'.z u) ≤ subringInProof_16 := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      have h1 := PowEqZeroIffSqrtNonnegTheory.distBound_86 (D'.z (Fin.last k)) (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂ hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B'))
      have h2 : radius (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂ hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')) ≤ hi * (4 * sc.T) := by
        rw [← RadialMetricAction.boxIdentity, RadialMetricAction.valuationIdentity_3, Real.coe_toNNReal _ (by linarith)]
        exact mul_le_mul_of_nonneg_left hAddBound_16 (by linarith)
      have h3 := mul_nonneg algebraMapInProof_146 hT0Impl.le
      rw [subringInProof_526]; linarith
    | cast u =>
      have h1 := PowEqZeroIffSqrtNonnegTheory.distBound_86 (D'.z u.castSucc) (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z))
      have h2 : radius (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z)) ≤ σ' * (4 * sc.T) := by
        rw [RadialMetricAction.valuationIdentity_3]; exact mul_le_mul_of_nonneg_left (hHBound u) (by positivity)
      have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ hi) hT0Impl.le
      have h4 := hDistIdentity_7 u
      rw [subringInProof_526]; linarith
  have hCastSuccEqZMod_2 : ∀ u : Fin k, D'.g u.castSucc = zMod_9 (ν u) := fun u => by rw [hg']; exact hCastSuccIdentity u
  have hLastEqSupportMonomial : D'.g (Fin.last k) = BinaryForms.toZeroMatrix OnePoint.infty := by rw [hg']; exact lastCasesInProof_2
  have parInProof_21 := hP c (by omega) w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh J ν hν hk3 hkT realInProof_57 σ'
    hσ1 realInProof_65 hMulLeCard hΛ B' Z hU s realInProof_43 zMod_271 D' hCastSuccEqZMod_2 hLastEqSupportMonomial η subringInProof_16 hValueNonneg_21 hLe_61 hSubringEqBy_3 insertOnePoint hDistIdentity_7 hDistEqTran
  have evalInProof_31 : IsUniformLocal (fun o => zMod_2 (B' o) (Z o)) := FamilyOperations.comapGt boxGtZMod (pairVariables B' Z) hU
  have hy : w.IsHomogeneousSubalgebraCondition Y (sc.G ^ 4) (sc.G ^ 20) t :=
    hA c (by omega) w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC J s realInProof_43 _ evalInProof_31
  have hy0 : Y.firstMoment = 0 := (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).mean _ evalInProof_31
  have expInProof_149 : 1 ≤ H := hC.oneBound_4
  have hLogEqBy_5 : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (ne_of_gt (by linarith))] at h1
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 := hC.hLogLePow_5
    have h4 := mul_le_mul_of_nonneg_right hTBound_2 hT0Impl.le
    have h5 : sc.T ^ 2 = sc.T * sc.T := sq _
    linarith
  have differentiableOnEqExp : ∀ v, Real.log (1 + |(ν v : ℝ)|) ≤ sc.T ^ 2 := fun v =>
    hLogEqBy_5 _ (realInProof_57 v)
  have logInProof_155 : Real.log (1 + |(s : ℝ)|) ≤ sc.T ^ 2 := hLogEqBy_5 _ realInProof_43
  set S : ℝ := 2 * (D'.sumR : ℝ) + sc.G ^ 4 + 2 with hSdef
  have hCardLeR : (D'.sumR : ℝ) = (k + 1) * R := by
    unfold BinaryForms.Data.sumR
    simp only [hR', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    push_cast; ring
  have hDepthEqBy_2 : (2 : ℝ) ≤ R := by
    have : (0 : ℝ) ≤ (σ' : ℝ) * sc.G ^ 5 := mul_nonneg algebraMapInProof_146 (pow_nonneg (by linarith) 5)
    linarith
  have flipApply : (1 : ℝ) ≤ D'.sumR := by
    rw [hCardLeR]
    have := mul_le_mul (by linarith : (1 : ℝ) ≤ k + 1) (by linarith : (1 : ℝ) ≤ R) zero_le_one (by linarith)
    linarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with hAlgebraMapEqEval
  have hMatrixIdentity_3 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hPowEqBy_695 : (D'.sumR : ℝ) ≤ 2 * X ^ 8 := by
    rw [hCardLeR]; exact PowEqZeroIffSqrtNonnegTheory.addLePow_81 coefficientNormInProof hIndepGt hEquivMapDomain hExpEqBy_9 (by linarith) hR2Impl
  have hDivisorsImageNonneg : 0 ≤ ∑ v, w.d.D (D'.z v) := Finset.sum_nonneg fun v _ => ArakelovDegree.valueNonneg_4 w.d (hfin' v)
  have numInProof_5 : ∑ v, w.d.D (D'.z v) ≤ 4 * X ^ 23 := by
    have h1 : ∑ v, w.d.D (D'.z v) ≤ ∑ _v : Fin (k + 1), ((σ' : ℝ) + hi) * sc.G ^ 20 :=
      Finset.sum_le_sum fun v _ => hAbsNormEqZeroIff v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    exact PowEqZeroIffSqrtNonnegTheory.divisorsImageLePow_4 coefficientNormInProof hIndepGt hEquivMapDomain hExpEqBy_9 hMatrixIdentity_3 hsh (by linarith) h1
  have hbig := ClearValueLogLeSelfTheory.divisorsImageLePow_3 (dEqAdd := (D'.sumR : ℝ)) (divisorsImage := ∑ v, w.d.D (D'.z v)) (t := t) (S := S)
    hTBound_2 hIndepGt hEquivMapDomain flipApply hPowEqBy_695 hDivisorsImageNonneg numInProof_5 hΛ (by omega) htdef hSdef
  have hMvPolynomialIdentity_6 : existsLinearMapMkContinuous w D' sc.T + (logInProof_47 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) =
      2 * (D'.sumR : ℝ) * (∑ v, w.d.D (D'.z v) + 2000 * (D'.sumR : ℝ) ^ 2 * (sc.T ^ 2 + Real.log (2 * D'.sumR))) +
        (∑ v, w.d.D (D'.z v) + (D'.sumR : ℝ) ^ 2 * sc.T ^ 2 +
          2000 * (D'.sumR : ℝ) ^ 2 * (sc.T ^ 2 + Real.log (2 * D'.sumR)) + sc.G ^ 20 + 2000 * S * (2 * S / t)) := by
    unfold existsLinearMapMkContinuous logInProof_47; ring
  obtain ⟨K, hK0, hValueNonneg_77, derivationInProof_134⟩ := ClearValueLogLeSelfTheory.isAlgebraicLeAffineHeight (ε := 2 * t)
    (A := existsLinearMapMkContinuous w D' sc.T + (logInProof_47 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t))) (S := S) (τ := t)
    (by linarith) sc.ω.hValuePos_5 ht0Impl.le (by rw [hMvPolynomialIdentity_6]; exact hbig)
  have hε : 2 * t + existsLinearMapMkContinuous w D' sc.T / (K * sc.ω.Λ) +
      (logInProof_47 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) / (K * sc.ω.Λ) < 1 := by
    have e : 2 * t + existsLinearMapMkContinuous w D' sc.T / (K * sc.ω.Λ) +
        (logInProof_47 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) / (K * sc.ω.Λ) =
        2 * t + (existsLinearMapMkContinuous w D' sc.T + (logInProof_47 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t))) / (K * sc.ω.Λ) := by
      rw [add_div]; ring
    rw [e]; exact hValueNonneg_77
  have hmainImpl := BotEqZeroGoodReductionTheory.powLeMatrix_21 w sc.ω D' ν hCastSuccEqZMod_2 hLastEqSupportMonomial hfin' coefficientNormInProof differentiableOnEqExp s zMod_271 logInProof_155 hy hy0 ht0Impl
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 4; rw [hSdef]; linarith)
    (by have : (0 : ℝ) ≤ D'.sumR := Nat.cast_nonneg _; rw [hSdef]; linarith) hK0 parInProof_21 hε
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hdfImpl : dist (D.saturatedFiltration.fiber ((s : ℚ), 1)) (D'.saturatedFiltration.fiber ((s : ℚ), 1)) ≤
      ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10) := by
    refine (BinaryForms.distBound_11 D D' hg'.symm _ hp).trans ?_
    calc ∑ v, dist (D.z v) (D'.z v) ≤ ∑ _v : Fin (k + 1), (3 * (((σ' : ℝ) + hi) * t) + 10) :=
          Finset.sum_le_sum fun v _ => homogeneousComponentMemMove v
      _ = ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hip := matrixLeDist_2 Y (D.saturatedFiltration.fiber ((s : ℚ), 1)) (D'.saturatedFiltration.fiber ((s : ℚ), 1))
  rw [matrixIdentity Y, matrixIdentity Y] at hip
  have hMatrixIdentity_9 := (abs_le.mp hip).1
  have hFinitePlace : radius (D'.saturatedFiltration.fiber ((s : ℚ), 1)) ≤ ((k : ℝ) + 1) * subringInProof_16 := by
    refine (ArtinLSeries.CardEqZeroIffUnivEqEmptyTheory.sumBound_58 D' hp).trans ?_
    calc ∑ v, radius (D'.z v) ≤ ∑ _v : Fin (k + 1), subringInProof_16 := Finset.sum_le_sum fun v _ => insertOnePoint v
      _ = ((k : ℝ) + 1) * subringInProof_16 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hsq2 : √(4 * (D'.sumR : ℝ) * K) ≤ t :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by
      have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 4; rw [hSdef]; linarith) hK0.le :
      4 * (D'.sumR : ℝ) * K ≤ 8 * S * K)).trans derivationInProof_134
  set oneLeMulOfOneLeOfOneLe := radius Y with lastInProof_14
  set hLamEqLamSubmodule := radius (D'.saturatedFiltration.fiber ((s : ℚ), 1)) with lastInProof_12
  set subalgebraInProof_4 := 2 * (t + 4 * t) + √(8 * S * K) with subalgebraSupport
  have hValueNonneg_106 : 0 ≤ oneLeMulOfOneLeOfOneLe := valueNonneg _
  have hValueNonneg_88 : 0 ≤ hLamEqLamSubmodule := valueNonneg _
  have hSqrtNonnegIdentity_2 : 0 ≤ subalgebraInProof_4 := by rw [subalgebraSupport]; have := Real.sqrt_nonneg (8 * S * K); linarith
  have hE0 : subalgebraInProof_4 ≤ 11 * t := by rw [subalgebraSupport]; linarith
  have hk1Impl : (k : ℝ) + 1 ≤ 2 * k := by linarith
  have hk0Impl : (0 : ℝ) ≤ k := by linarith
  have algebraMapInProof_146 : (0 : ℝ) ≤ σ' := by linarith
  set W : ℝ := (k : ℝ) ^ 2 * σ' * sc.T * t with hWdef
  have hPolynomialGtAlgebraMap : 0 ≤ W := by
    rw [hWdef]; exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) algebraMapInProof_146) hT0Impl.le) ht0Impl.le
  have hs1 : ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * oneLeMulOfOneLeOfOneLe ≤ 40 * W := by
    have a1 : ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) ≤ (2 * k) * (5 * ((k * σ') * t)) := by gcongr
    calc ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * oneLeMulOfOneLeOfOneLe ≤ (2 * k) * (5 * ((k * σ') * t)) * (4 * sc.T) :=
          mul_le_mul a1 logInProof_151 hValueNonneg_106 (mul_nonneg (by linarith) (mul_nonneg (by norm_num)
            (mul_nonneg (mul_nonneg hk0Impl algebraMapInProof_146) ht0Impl.le)))
      _ = 40 * W := by rw [hWdef]; ring
  have hSubringEqGcongr : subringInProof_16 ≤ 10 * (k * σ') * sc.T := hSubringEqBy_3.trans (by gcongr)
  have hMulEqGcongr_3 : η ≤ 5 * (k * σ') := hLe_61.trans (by gcongr)
  have hs2Impl : t * (((k : ℝ) + 1) * (subringInProof_16 + η + ((σ' : ℝ) + hi) * t)) ≤ 32 * W := by
    have a1 : subringInProof_16 + η + ((σ' : ℝ) + hi) * t ≤ 16 * (k * σ') * sc.T := by
      have : ((σ' : ℝ) + hi) * t ≤ (k * σ') * 1 := mul_le_mul hsh (by linarith) ht0Impl.le (by positivity)
      have hMulIdentity_212 : (0 : ℝ) ≤ k * σ' := by positivity
      have := mul_le_mul_of_nonneg_left coefficientNormInProof hMulIdentity_212
      linarith
    have a2 : ((k : ℝ) + 1) * (subringInProof_16 + η + ((σ' : ℝ) + hi) * t) ≤ (2 * k) * (16 * (k * σ') * sc.T) :=
      mul_le_mul hk1Impl a1 (by
        have h1 := mul_nonneg hAddNonneg ht0Impl.le; have h2 := mul_nonneg hAddNonneg hT0Impl.le
        rw [subringInProof_526]; linarith) (by linarith)
    calc t * (((k : ℝ) + 1) * (subringInProof_16 + η + ((σ' : ℝ) + hi) * t)) ≤ t * ((2 * k) * (16 * (k * σ') * sc.T)) :=
          mul_le_mul_of_nonneg_left a2 ht0Impl.le
      _ = 32 * W := by rw [hWdef]; ring
  have honeImpl : (1 : ℝ) ≤ (k : ℝ) ^ 2 * σ' :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ k)) hEquivMapDomain
  have hEquivIdentity : t * oneLeMulOfOneLeOfOneLe ≤ 4 * W := by
    calc t * oneLeMulOfOneLeOfOneLe ≤ t * (4 * sc.T) := mul_le_mul_of_nonneg_left logInProof_151 ht0Impl.le
      _ ≤ 4 * W := by
          have := mul_le_mul_of_nonneg_right honeImpl (mul_nonneg hT0Impl.le ht0Impl.le)
          rw [hWdef]; linarith
  have hSBound_4 : (hLamEqLamSubmodule + oneLeMulOfOneLeOfOneLe) * subalgebraInProof_4 ≤ 264 * W := by
    have a1 : hLamEqLamSubmodule + oneLeMulOfOneLeOfOneLe ≤ 24 * ((k : ℝ) ^ 2 * σ' * sc.T) := by
      have b1Impl : hLamEqLamSubmodule ≤ (2 * k) * (10 * (k * σ') * sc.T) := hFinitePlace.trans (mul_le_mul hk1Impl hSubringEqGcongr (by
        have h2 := mul_nonneg hAddNonneg hT0Impl.le; rw [subringInProof_526]; linarith) (by linarith))
      have b2Impl : oneLeMulOfOneLeOfOneLe ≤ 4 * ((k : ℝ) ^ 2 * σ' * sc.T) := logInProof_151.trans (by
        have := mul_le_mul_of_nonneg_right honeImpl hT0Impl.le
        linarith)
      linarith
    calc (hLamEqLamSubmodule + oneLeMulOfOneLeOfOneLe) * subalgebraInProof_4 ≤ (24 * ((k : ℝ) ^ 2 * σ' * sc.T)) * (11 * t) := mul_le_mul a1 hE0 hSqrtNonnegIdentity_2 (by
          have := mul_nonneg (mul_nonneg (sq_nonneg (k : ℝ)) algebraMapInProof_146) hT0Impl.le; linarith)
      _ = 264 * W := by rw [hWdef]; ring
  have absDiv : subalgebraInProof_4 ^ 2 / 2 ≤ 61 * W := by
    have a1 : subalgebraInProof_4 ^ 2 ≤ (11 * t) ^ 2 := pow_le_pow_left₀ hSqrtNonnegIdentity_2 hE0 2
    have a2 : (11 * t) ^ 2 ≤ 121 * t := by
      have := mul_le_mul_of_nonneg_left ht1Impl ht0Impl.le
      have e : (11 * t) ^ 2 = 121 * (t * t) := by ring
      linarith
    have a3 : t ≤ W := by
      rw [hWdef]
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * σ' * sc.T := one_le_mul_of_one_le_of_one_le honeImpl coefficientNormInProof
      have := mul_le_mul_of_nonneg_right h1 ht0Impl.le
      linarith
    linarith
  have hSumUnivSixIdentity : √(4 * (D'.sumR : ℝ) * K) * oneLeMulOfOneLeOfOneLe ≤ 4 * W := by
    calc √(4 * (D'.sumR : ℝ) * K) * oneLeMulOfOneLeOfOneLe ≤ t * oneLeMulOfOneLeOfOneLe := mul_le_mul_of_nonneg_right hsq2 hValueNonneg_106
      _ ≤ 4 * W := hEquivIdentity
  have hWT : 401 * W ≤ k * σ' * (sc.T ^ c₁)⁻¹ := by
    rw [htc, hWdef]
    have a1 : 401 * sc.T ^ 2 ≤ sc.T ^ 8 := by
      have : sc.T ^ 8 = sc.T ^ 2 * sc.T ^ 6 := by ring
      rw [this]
      have h6Impl : (401 : ℝ) ≤ sc.T ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) hTBound_2 6
        norm_num at this; linarith
      have := mul_le_mul_of_nonneg_left h6Impl (sq_nonneg sc.T)
      linarith
    have a2 : (k : ℝ) ^ 2 * σ' * sc.T * t ≤ k * σ' * sc.T ^ 2 * t := by
      have h1 : (k : ℝ) ^ 2 ≤ k * sc.T := by rw [sq]; exact mul_le_mul_of_nonneg_left hExpEqBy_9 hk0Impl
      have onePoint_32 : (0 : ℝ) ≤ σ' * sc.T * t := mul_nonneg (mul_nonneg algebraMapInProof_146 hT0Impl.le) ht0Impl.le
      have := mul_le_mul_of_nonneg_right h1 onePoint_32
      have e1 : (k : ℝ) ^ 2 * σ' * sc.T * t = (k : ℝ) ^ 2 * (σ' * sc.T * t) := by ring
      have e2 : (k : ℝ) * σ' * sc.T ^ 2 * t = (k * sc.T) * (σ' * sc.T * t) := by ring
      linarith
    have a3 : 401 * (k * σ' * sc.T ^ 2 * t) ≤ k * σ' * (sc.T ^ 8 * t) := by
      have hMulEqMulNonneg_96 : (0 : ℝ) ≤ k * σ' * t := mul_nonneg (mul_nonneg hk0Impl algebraMapInProof_146) ht0Impl.le
      have := mul_le_mul_of_nonneg_right a1 hMulEqMulNonneg_96
      have e1 : 401 * ((k : ℝ) * σ' * sc.T ^ 2 * t) = 401 * sc.T ^ 2 * (k * σ' * t) := by ring
      have e2 : (k : ℝ) * σ' * (sc.T ^ 8 * t) = sc.T ^ 8 * (k * σ' * t) := by ring
      linarith
    linarith
  have hCardBound_23 : 14 * ((k : ℝ) + 1) * oneLeMulOfOneLeOfOneLe + 2 * Fintype.card Pl ≤
      c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k)) / 2 := by
    have hCardEqCardLeOfInjective : 2 * Fintype.card Pl + Fintype.card rInProof_4 = Fintype.card σ := by
      have := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
      omega
    have hOneStrictBound_2 : 0 < Fintype.card σ → 1 ≤ Θ := fun hpos => by
      obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.mp hpos
      have hValueEqZero_29 : sc.T ≤ (Q α : ℝ) := by
        have h1 := hC.hLe_4 α
        have h2 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
        have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
        have h4 := mul_le_mul h2 h3 hT0Impl.le (by positivity)
        linarith
      have h1 : 1 ≤ Real.log (Q α) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans (hTBound_2.trans hValueEqZero_29)
      exact h1.trans (hHconst_2 α)
    exact PowEqZeroIffSqrtNonnegTheory.addLeLog_18 hk3 (by omega) (by omega) (by linarith) hValueNonneg_106 hMBound_6 (Nat.cast_nonneg _) hOneStrictBound_2
      (hLogBound_64 s realInProof_43 B' Z hU).1
  have e1 : ((k : ℝ) + 1) * (η + ((σ' : ℝ) + hi) * t) * oneLeMulOfOneLeOfOneLe =
      4 * (((k : ℝ) + 1) * oneLeMulOfOneLeOfOneLe) + ((k : ℝ) + 1) * (2 * (((σ' : ℝ) + hi) * t)) * oneLeMulOfOneLeOfOneLe := by rw [antidiagonalTupleInProof_5]; ring
  have e2 : oneLeMulOfOneLeOfOneLe * (((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10)) =
      10 * (((k : ℝ) + 1) * oneLeMulOfOneLeOfOneLe) + ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t)) * oneLeMulOfOneLeOfOneLe := by ring
  have e3Impl : ((k : ℝ) + 1) * (2 * (((σ' : ℝ) + hi) * t)) * oneLeMulOfOneLeOfOneLe + ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t)) * oneLeMulOfOneLeOfOneLe =
      ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * oneLeMulOfOneLeOfOneLe := by ring
  have e4 : 14 * ((k : ℝ) + 1) * oneLeMulOfOneLeOfOneLe = 14 * (((k : ℝ) + 1) * oneLeMulOfOneLeOfOneLe) := by ring
  have hdn := mul_le_mul_of_nonneg_left hdfImpl hValueNonneg_106
  linarith [hmainImpl, hMatrixIdentity_9, hdn, e1, e2, e3Impl, e4, hs1, hs2Impl, hSBound_4, absDiv, hSumUnivSixIdentity, hWT, hCardBound_23]

end ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory
