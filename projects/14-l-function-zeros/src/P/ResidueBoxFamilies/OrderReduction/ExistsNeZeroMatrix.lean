module

public import P.ResidueBoxFamilies.OrderReduction.MvPolynomialLeSqrt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.BoxShearEstimates

set_option maxHeartbeats 800000 in
theorem existsNeZeroMatrix_18 (hS : NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε S S₁ realInProof_39 : ℝ}
    (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    padicAlgCl c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (e.matrixInProof_10 a q α) ∧ Real.log (q α) ≤ z ∧ Real.log (e.matrixInProof_10 a q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → realInProof_39 ≤ (sc.T)⁻¹ → R ≤ S₁ / 2 → (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 →
    Real.log S₁ ≤ Θ → 1 ≤ Fintype.card σ →
    (∀ v v', (a : ℤ) * (ν v - ν v') + 1 ≠ 0) → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.matrixInProof_10 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (s : mvPolynomialInProof_2 w sc h η (matrixInProof_118 A f) q D R o ε) (R' : ℕ),
      (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤ R' →
      (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6) →
    ∀ (X₀ : MixedSampleSpace → Box q), IsUniformLocal X₀ → ∀ (mvPolynomialInProof_7 : Fin k → w.A.M.F) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (mvPolynomialInProof_7 v) R'),
      (∀ v, dist (mvPolynomialInProof_7 v) (t • (e.famBox_2 (ν v) s.y).Y X₀) ≤ t * (o + 3 * realInProof_39) + 4) →
      (∀ v, radius (mvPolynomialInProof_7 v) ≤ t * (Real.sqrt (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_118 A f))) +
          (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ))) ∧
      lam * (Real.sqrt (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_148 e h η lam A f))) -
          (ε + Θ ^ c₀ * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc))) * Real.sqrt (Fintype.card σ : ℝ)) ≤
        radius ((dataInProof hH.inj mvPolynomialInProof_7 R' hz).saturatedFiltration.fiber ((1 : ℚ), 0)) := by
  obtain ⟨spanBoundSubmodule, hI⟩ := existsNeZeroMatrix_7 hS
  refine ⟨spanBoundSubmodule + 2, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl rInProof_4 hIIdentityIdentity lamInProof_127 lamInProof_128 lamInProof_133 e f A q iq a lamInProof_132 k ν Hn J ϖ lam t D R o ε S S₁ realInProof_39
    hH hMaxEqBy_2 tendstoFilter_6 hSup hlo hLogLeU hqz hz1Impl cardInProof_128 hMBound_6 submoduleFrame_36 hRBound_2 submoduleFrame_37 hrrImpl hδr hRS submoduleFrame_2 hDS submoduleFrame_38 hM1 hptImpl hONonneg_2 ho hε0 hSubMemPow
    hPowEqLeSelfPow_4 mvPolynomialInProof_1059 hDifferentiableAtIdentity hU s R' hPowEqLeCeil hHRIdentity X₀ hValuationIdentity_3 mvPolynomialInProof_7 hzI distMvPolynomial
  classical
  have hT : ResidueFamilyEstimates.TendstoNhdsCondition sc := hH.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogEqLogNonneg_5 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
  have ht : sc.T ≤ (t : ℝ) := isPreconnectedInProof_12.trans tendstoFilter_6
  have ht0Impl : (0 : ℝ) < t := by linarith
  have hSubtypeDistinct_3 : (0 : ℝ≥0) < t := by exact_mod_cast ht0Impl
  have hk0Impl : 0 < k := by have := hH.powLeCur; omega
  have realInProof_76 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have hOneLeSM : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt realInProof_76
  have hSqrtEqCard : Real.sqrt (Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt (by positivity)
  set s2 : ℝ := sc.T ^ (-(1 / 2 : ℝ)) with hs2Impl
  have hRInProof_3 : 0 ≤ s2 := by positivity
  have hPowIdentity_241 : s2 ^ 2 = sc.T⁻¹ := by
    rw [hs2Impl, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num [Real.rpow_neg_one]
  have hmarkedImpl : 100 * s2 ≤ o₁ sc := SqrtEqZeroNodesTheory.powBoundInProof_523 hT
  have hUnfoldIdentity_18 : 0 ≤ o₁ sc := by unfold o₁ ResidueFamilyEstimates.oneInProof; positivity
  have hByIdentity_540 : o₁ sc ≤ 1 := by
    unfold o₁ ResidueFamilyEstimates.oneInProof; exact Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hSqrtEqBy_45 : o₁ sc ≤ Real.sqrt (o₁ sc) := by
    have h1 := Real.sqrt_le_sqrt hByIdentity_540
    rw [Real.sqrt_one] at h1
    calc o₁ sc = Real.sqrt (o₁ sc) * Real.sqrt (o₁ sc) := (Real.mul_self_sqrt hUnfoldIdentity_18).symm
      _ ≤ Real.sqrt (o₁ sc) * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (o₁ sc) := mul_one _
  have habs : 300 * sc.T⁻¹ ≤ o₁ sc := mulBoundInProof_76 hT le_rfl
  have hOneDivPosIdentity_3 : 0 ≤ sc.T⁻¹ := by positivity
  have hAlgOfSizeIdentity : (t : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ hT0Impl ht
  have hRInProof_6 : 0 ≤ (t : ℝ)⁻¹ := by positivity
  have httImpl : (t : ℝ) * (t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ ht0Impl.ne'
  have hLogLePow_14 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) hz1Impl) cardInProof_128
  have hPowEqPowLePowRight_4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hCardIdentity_150 : (Fintype.card σ : ℝ) ≤ sc.T := hLogLePow_14.trans hPowEqPowLePowRight_4
  have hSqrtEqBy_37 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ 1 := by
    have h1 : (Real.sqrt (Fintype.card σ : ℝ) * s2) ^ 2 ≤ 1 := by
      rw [mul_pow, hSqrtEqCard, hPowIdentity_241, ← div_eq_mul_inv, div_le_one hT0Impl]; exact hCardIdentity_150
    by_contra hc
    push_neg at hc
    have h2 := mul_lt_mul'' hc hc zero_le_one zero_le_one
    rw [sq] at h1
    linarith
  have hCardEqBy_138 : (Fintype.card σ : ℝ) * sc.T⁻¹ ≤ Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    have h1 : (Fintype.card σ : ℝ) * sc.T⁻¹ = (Real.sqrt (Fintype.card σ : ℝ) * s2) ^ 2 := by
      rw [mul_pow, hSqrtEqCard, hPowIdentity_241]
    rw [h1, sq]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) hRInProof_3) hSqrtEqBy_37
  have hValuationEqPowLtOne_2 := SqrtEqZeroNodesTheory.sqrtBound_33 hH.powBoundInProof_9 hH.hPowEqLog_2 hH.hValueNonneg_7
  have hPl := SqrtEqZeroNodesTheory.cardBound_152 e
  have hSqrtEqSqrtLeSqrt_2 : Real.sqrt (2 * Fintype.card Pl : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_le_sqrt hPl

  have hMvPolynomialIdentity_91 := fun v => SqrtEqZeroNodesTheory.mvPolynomialLeSqrt hH ht realInProof_76 ho hδr s X₀ hValuationIdentity_3 mvPolynomialInProof_7 distMvPolynomial v
  have hH0 := hH.nodes ⟨0, hk0Impl⟩
  set wi : ℤ := ν ⟨0, hk0Impl⟩ with hwi
  have hDivSelfIdentity : 0 ≤ wi := by have := hH0.1; omega
  have hRInProof_4 : (wi : ℝ) ≤ Hn := hH0.2
  have hOneLeHn : (1 : ℝ) ≤ Hn := le_trans (by exact_mod_cast hH0.1) hRInProof_4
  have hEvalGtElim : AlgNumberFieldDegPadicValNatData a ν Hn wi := ⟨hDivSelfIdentity, hRInProof_4, fun v => hptImpl _ v⟩
  have hh1Impl : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hMaxEqBy_2.maxBound
  have hhT : h * sc.T ≤ sc.G :=
    le_trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof) (by omega)) hMaxEqBy_2.hPowBound_5
  have hIndepGt : sc.T ≤ sc.G := le_trans (le_mul_of_one_le_left hT0Impl.le hh1Impl) hhT
  have hFInProof_3 : h ≤ sc.G := le_trans (le_mul_of_one_le_right (by linarith) coefficientNormInProof) hhT
  have realInProof_49 : (t : ℝ) ≤ sc.G := hH.wLeV.trans hFInProof_3
  have hPowEqLeTrans_13 : (10 : ℝ) ≤ sc.G :=
    le_trans (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 5000 ≠ 0)) hT.1) hIndepGt
  have hG3 : (1000 : ℝ) ≤ sc.G ^ 3 := by
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) hPowEqLeTrans_13 3
  have mvPolynomialInProof_45 : 1000 * sc.G ^ 2 ≤ sc.G ^ 5 := by
    have : sc.G ^ 5 = sc.G ^ 2 * sc.G ^ 3 := by ring
    rw [this, mul_comm (1000 : ℝ)]; exact mul_le_mul_of_nonneg_left hG3 (sq_nonneg _)
  set R'' : ℕ := ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 with hR''
  have hSubgroupDistinct : 0 ≤ (t : ℝ) * sc.G ^ 5 := by positivity
  have hREqBy_3 : (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' := by
    rw [hR'']; push_cast; linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have hREqBy_5 : (R'' : ℝ) ≤ t * sc.G ^ 5 + 3 := by
    rw [hR'']; push_cast; linarith [Nat.ceil_lt_add_one hSubgroupDistinct]
  have hREqBy_2 : (R'' : ℝ) ≤ sc.G ^ 7 := by
    have h6Impl : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 := by
      have := mul_le_mul_of_nonneg_right realInProof_49 (by positivity : (0 : ℝ) ≤ sc.G ^ 5)
      calc (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 := this
        _ = sc.G ^ 6 := by ring
    have hPowEqOneLePow : (1 : ℝ) ≤ sc.G ^ 6 := one_le_pow₀ (by linarith)
    have h7 : sc.G ^ 7 = sc.G * sc.G ^ 6 := by ring
    have h8Impl : 10 * sc.G ^ 6 ≤ sc.G * sc.G ^ 6 := mul_le_mul_of_nonneg_right hPowEqLeTrans_13 (by positivity)
    linarith
  have hREqBy_4 : sc.G ^ 5 ≤ (R'' : ℝ) / t := by
    rw [le_div_iff₀ ht0Impl]; linarith
  have hLogEqBy_172 : (3 : ℝ) ≤ Real.log sc.T := by
    have h1 := Real.log_le_log (by positivity) hT.1
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have hPowEqLeTrans : (3 : ℝ) ≤ Θ := hLogEqBy_172.trans hMaxEqBy_2.logBound_22
  have hPowBound_3 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hMaxEqBy_2.hPowBound_10
  have hSqrtIdentity_9 : Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T :=
    (SqrtEqZeroNodesTheory.sqrtLeX_2 realInProof_76).trans hCardIdentity_150
  have hCardEqOneLeMulOfOneLeOfOneLe_3 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) * z := one_le_mul_of_one_le_of_one_le realInProof_76 hz1Impl
  have hSqrtIdentity_20 : Real.sqrt ((Fintype.card σ : ℝ) * z) ≤ sc.T :=
    (SqrtEqZeroNodesTheory.sqrtLeX_2 hCardEqOneLeMulOfOneLeOfOneLe_3).trans (cardInProof_128.trans hPowEqPowLePowRight_4)
  have hLogEqLogNonneg_42 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have primeCondition_23 : R ≤ Θ * Real.sqrt (Fintype.card σ : ℝ) := by
    rwa [div_le_iff₀ (by linarith)] at hRBound_2
  have hbig : R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 := by
    have a1 : Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T * sc.T :=
      mul_le_mul hPowBound_3 hSqrtIdentity_9 (Real.sqrt_nonneg _) hT0Impl.le
    have a2 : Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ sc.T * sc.T :=
      mul_le_mul hSqrtIdentity_20 (submoduleFrame_38.trans hPowBound_3) hLogEqLogNonneg_42 hT0Impl.le
    have a3 : sc.T * sc.T ≤ sc.G ^ 2 := by rw [sq]; exact mul_le_mul hIndepGt hIndepGt hT0Impl.le (by linarith)
    have a4Impl : (1 : ℝ) ≤ sc.G ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have hREqBy : (R' : ℝ) ≤ R'' := by
    have := mul_le_mul_of_nonneg_left hbig ht0Impl.le
    linarith
  have hRIdentity : R' ≤ R'' := by exact_mod_cast hREqBy

  have hValuationEqBy : R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ (R' : ℝ) / t := by
    rw [le_div_iff₀ ht0Impl]; linarith
  have hyR : ∀ v, CoeffCondition_3 (e.famBox_2 (ν v) s.y) ((R' : ℝ) / t) (o + 3 * realInProof_39) := fun v =>
    ArtinLSeries.CutOutInWeightImpl.MeasureTheoryMonoTheory.coeffCondition_4 (coeffCondition_7 (rationalPointFamBox e (ν v) hrrImpl (fun α => (hqz α).2.1) hz1Impl submoduleFrame_2 hRS hDS s.rat)) hValuationEqBy
  set o' : ℝ := o + 3 * realInProof_39 + (Fintype.card σ + 3) / sc.T with ho'
  have hAddEqHo : o + 3 * realInProof_39 ≤ o' := by rw [ho']; have : 0 ≤ ((Fintype.card σ : ℝ) + 3) / sc.T := by positivity
                                                    linarith
  have hMulNonnegIdentity : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) hrrImpl.hPowBound_6
  have hValueNonneg : 0 ≤ realInProof_39 := le_trans (by positivity) hrrImpl.hLe_9
  have hCardEqHo : ((Fintype.card σ : ℝ) + 3) / sc.T ≤ o' := by rw [ho']; linarith
  have hy : ∀ v, CoeffCondition_3 (e.famBox_2 (ν v) s.y) ((R' : ℝ) / t) o' := fun v => SqrtEqZeroNodesTheory.coeffCondition_16 (hyR v) hAddEqHo
  have emptyInProof_10 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (R'' : ℝ) / t := by
    have b1Impl : sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left (hCardIdentity_150.trans hIndepGt) (by linarith)
    have b2Impl : Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ sc.G * sc.G :=
      mul_le_mul (hSqrtIdentity_9.trans hIndepGt) ((by linarith [Real.log_le_sub_one_of_pos hT0Impl] : Real.log sc.T ≤ sc.T).trans hIndepGt)
        hLogEqLogNonneg_5 (by linarith)
    have a4Impl : (1 : ℝ) ≤ sc.G ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have hy' : ∀ v, CoeffCondition_3 (e.famBox_2 (ν v) (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)) ((R'' : ℝ) / t) o' := fun v =>
    SqrtEqZeroNodesTheory.coeffCondition_16 (ArtinLSeries.CutOutInWeightImpl.MeasureTheoryMonoTheory.coeffCondition_4 (coeffConditionGtCard_2 e s.ζ s.good (ν v) hT hLogLePow_14) emptyInProof_10) hCardEqHo
  obtain ⟨X, hX, -⟩ := isRatLeSqrt (Box (e.matrixInProof_10 a q)) hValuationIdentity_3.1
  have hOneLeLog_2 := rInProof_2 hH.inj hH.completionIdentityGt wi hk0Impl hEvalGtElim.2.2 hSubtypeDistinct_3 hRIdentity hy hy' s.isOpenMemTarget X hX
  have hcell : ∀ α, ∃ ζ : NeZeroFamZModCellData w sc (e.matrixInProof_10 a q α) ((matrixInProof_148 e h η lam A f α).of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro α
    refine (hSup _ (lamInProof_21 hH α)).2 (e.matrixInProof_10 a q α) ?_ ?_
    · have := (hqz α).1
      have : 0 ≤ (c : ℝ) * Real.log sc.T := by positivity
      linarith
    · have h1 := (hqz α).2.2
      have h2 := hDifferentiableAtIdentity α
      have h3 : 0 ≤ Real.log (q α) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      have h4 : 0 ≤ Real.log Hn := Real.log_nonneg hOneLeHn
      have h5 : 0 ≤ (c : ℝ) * Real.log sc.T := by positivity
      linarith
  choose ζ' hζ' using hcell
  have hCIdentity_3 : (spanBoundSubmodule : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : spanBoundSubmodule + 1 ≤ c)
  have hLogIdentity_366 : (spanBoundSubmodule : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by linarith) hLogEqLogNonneg_5
  have evalRenameInProof : ∀ α, zc + spanBoundSubmodule * Real.log sc.T ≤ Real.log (q α) ∧ zc + spanBoundSubmodule * Real.log sc.T ≤ Real.log (e.matrixInProof_10 a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.matrixInProof_10 a q α) ≤ z := by
    intro α
    have hq0Impl : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hMatrixEqPosOfNeZero : (0 : ℝ) < e.matrixInProof_10 a q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hqa : Real.log (e.matrixInProof_10 a q α) ≤ Real.log 2 + Real.log (q α) := by
      rw [← Real.log_mul (by norm_num) hq0Impl.ne']
      exact Real.log_le_log hMatrixEqPosOfNeZero (by exact_mod_cast SqrtEqZeroNodesTheory.matrixLeMul_4 e hH.leSupMemUnivLe q α)
    have hl2Impl : Real.log 2 ≤ Real.log sc.T := by linarith [Real.log_two_lt_d9, hLogEqBy_172]
    have h1 := (hqz α).1
    have h2 : ((spanBoundSubmodule : ℝ) + 1) * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right hCIdentity_3 hLogEqLogNonneg_5
    exact ⟨by linarith, by linarith, (hqz α).2.1, (hqz α).2.2⟩
  have hLogBound_101 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + spanBoundSubmodule * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + spanBoundSubmodule * Real.log sc.T ≤ Real.log (e.matrixInProof_10 a q α) := fun α =>
    ⟨by linarith [(hPowEqLeSelfPow_4 α).1], by linarith [(hPowEqLeSelfPow_4 α).2]⟩
  have hLogIdentity_319 : ∀ α, 20 * Θ + spanBoundSubmodule * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [hDifferentiableAtIdentity α]
  have hPowEqLeTrans_88 : sc.T ^ spanBoundSubmodule ≤ (t : ℝ) := le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) tendstoFilter_6
  have dependsOnInProof_18 : padicAlgCl spanBoundSubmodule Θ sc h η (Fintype.card σ) := padicAlgCl.mono (by omega) hMaxEqBy_2
  have hId := hI hH dependsOnInProof_18 hPowEqLeTrans_88 hMBound_6 hSup hEvalGtElim hREqBy_3 hREqBy_2 evalRenameInProof cardInProof_128 hlo hLogLeU hLogBound_101 mvPolynomialInProof_1059 hLogIdentity_319 hU hM1 s.ζ ζ' s.good hζ' X hX

  have hsq1 : BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_148 e h η lam A f)) =
      ∑ α, rangeIoi sc.n ((matrixInProof_148 e h η lam A f α).of_applyInProof h η) ((matrixInProof_148 e h η lam A f α).of_applyInProof h η) := rfl
  have hSqrtBound_14 : Real.sqrt (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_148 e h η lam A f))) ≤
      radius ((FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y X) + Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    have h1 := (abs_le.1 (SqrtEqZeroNodesTheory.famProductSubmodules_4 hζ' hX)).1
    apply SqrtEqZeroNodesTheory.sqrtLeAdd_3 (valueNonneg _) (by positivity)
    rw [mul_pow, hSqrtEqCard, hPowIdentity_241, hsq1]
    have : (Fintype.card σ : ℝ) * (1 / sc.T) = Fintype.card σ * sc.T⁻¹ := by ring
    linarith
  set pt : ℤ × ℤ := ((a : ℤ) * wi + 1, (a : ℤ)) with rInProof_5
  have ha1Impl : 1 ≤ a := hH.completionIdentityGt.1
  have hAddZeroIdentity : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : ((a : ℤ) : ℚ) = 0 := by simpa [rInProof_5] using congrArg Prod.snd h0
    have h2 : (a : ℤ) = 0 := by exact_mod_cast h1
    omega
  have hNlt : radius ((e.famBox_7 hH.inj wi t R' hH.completionIdentityGt s.y).Y X) ≤
      radius ((aevalEqAlgebraMap hH.inj pt t R' (fun v => e.famBox_2 (ν v) s.y)).Y fun o => e.ex a wi (X o)) + Real.sqrt (2 * Fintype.card Pl) * ϖ :=
    ArtinLSeries.BoxShearEstimates.PiEquivPiSubtypeProdSqrtMulTheory.famBoxBound hH.completionIdentityGt hH.leSupMemUnivLe hDivSelfIdentity hRInProof_4 hOneLeHn hH.powBoundInProof_9 hH.completionIdentity hH.hPowEqLog_2
    hH.hValueNonneg_7 hH.inj t R' s.y X hX
  have transcendentalAlgebraMap_9 := hXEqvEq (aevalEqAlgebraMap hH.inj pt t R' (fun v => e.famBox_2 (ν v) s.y)) (fun o => e.ex a wi (X o)) X₀
    (comapGt (e.bijectiveBijectiveIffInjectiveAnd hH.completionIdentityGt wi) X hX) hValuationIdentity_3
  have hInjBound : ((k : ℝ) * t) * radius ((aevalEqAlgebraMap hH.inj pt t R' (fun v => e.famBox_2 (ν v) s.y)).Y X₀) ≤
      radius ((supportMonomialData_2 hH.inj t R' (fun v => e.famBox_2 (ν v) s.y) X₀).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    change ((k : ℝ) * t) * radius (((k : ℝ≥0) * t)⁻¹ •
      ((supportMonomialData_2 hH.inj t R' (fun v => e.famBox_2 (ν v) s.y) X₀).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment) ≤ _
    rw [valuationIdentity_3]
    have zeroLeCardDistinct : ((k : ℝ) * t) ≠ 0 := by positivity
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ zeroLeCardDistinct, one_mul]
    exact L2Filtration.rBound_2 (subEqOne w.A) _
  have htermImpl : ∀ v, dist (mvPolynomialInProof_7 v) (BinaryForms.roundedTruncation R' (t • (e.famBox_2 (ν v) s.y).Y X₀)) ≤ 3 * (t * (o + 3 * realInProof_39)) + 5 := by
    intro v
    obtain ⟨u, hu, hdu⟩ := hyR v X₀ hValuationIdentity_3
    have h1 := ArtinLSeries.SqrtOneDistLeMulTheory.LengthNilFoldrNilTheory.distLeAdd_49 hSubtypeDistinct_3 hu hdu
    have h2 := distMvPolynomial v
    linarith [dist_triangle (mvPolynomialInProof_7 v) (t • (e.famBox_2 (ν v) s.y).Y X₀) (BinaryForms.roundedTruncation R' (t • (e.famBox_2 (ν v) s.y).Y X₀))]
  have hdist : dist ((dataInProof hH.inj mvPolynomialInProof_7 R' hzI).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((supportMonomialData_2 hH.inj t R' (fun v => e.famBox_2 (ν v) s.y) X₀).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) ≤
      ∑ v, dist (mvPolynomialInProof_7 v) (BinaryForms.roundedTruncation R' (t • (e.famBox_2 (ν v) s.y).Y X₀)) :=
    BinaryForms.distBound_11 (dataInProof hH.inj mvPolynomialInProof_7 R' hzI) (supportMonomialData_2 hH.inj t R' (fun v => e.famBox_2 (ν v) s.y) X₀) rfl _ hAddZeroIdentity
  have hsum : ∑ v, dist (mvPolynomialInProof_7 v) (BinaryForms.roundedTruncation R' (t • (e.famBox_2 (ν v) s.y).Y X₀)) ≤ k * (3 * (t * (o + 3 * realInProof_39)) + 5) := by
    refine (Finset.sum_le_sum fun v _ => htermImpl v).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfeq : radius ((dataInProof hH.inj mvPolynomialInProof_7 R' hzI).saturatedFiltration.fiber ((1 : ℚ), 0)) =
      radius ((dataInProof hH.inj mvPolynomialInProof_7 R' hzI).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    rw [(dataInProof hH.inj mvPolynomialInProof_7 R' hzI).saturatedFiltration.oneMulSqrtSqEq (p := ((1 : ℚ), 0)) (by simp),
      (dataInProof hH.inj mvPolynomialInProof_7 R' hzI).saturatedFiltration.oneMulSqrtSqEq (p := ((pt.1 : ℚ), (pt.2 : ℚ))) hAddZeroIdentity]
  have hSLeUniv := SqrtEqZeroNodesTheory.distBound_74 ((supportMonomialData_2 hH.inj t R' (fun v => e.famBox_2 (ν v) s.y) X₀).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
    ((dataInProof hH.inj mvPolynomialInProof_7 R' hzI).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
  rw [dist_comm] at hSLeUniv
  have hc1 := SqrtEqZeroNodesTheory.distBound_74 ((e.famBox_7 hH.inj wi t R'' hH.completionIdentityGt (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y X)
    ((e.famBox_7 hH.inj wi t R' hH.completionIdentityGt s.y).Y X)
  rw [dist_comm] at hc1
  have hc2Impl := SqrtEqZeroNodesTheory.distBound_74 ((FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y X)
    ((e.famBox_7 hH.inj wi t R'' hH.completionIdentityGt (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y X)
  rw [dist_comm] at hc2Impl

  have hAevalGtElim : 0 ≤ (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) := by
    have : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.hValuePos_2.le _
    positivity
  have hSqrtEqSqrtNonneg_2 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have f1 : Real.sqrt (2 * Fintype.card Pl) * ϖ ≤ Real.sqrt (Fintype.card σ : ℝ) * ϖ :=
    mul_le_mul_of_nonneg_right hSqrtEqSqrtLeSqrt_2 hH.hValueNonneg_7
  have f2 : Real.sqrt (Fintype.card σ : ℝ) * ϖ ≤ Real.sqrt (Fintype.card σ : ℝ) * (2 * Real.sqrt ϖ) :=
    mul_le_mul_of_nonneg_left hValuationEqPowLtOne_2 hSqrtEqSqrtNonneg_2
  have powBoundCardGtMap : sc.T⁻¹ ≤ (Fintype.card σ : ℝ) * sc.T⁻¹ := le_mul_of_one_le_left hOneDivPosIdentity_3 realInProof_76
  have f3Impl : ((Fintype.card σ : ℝ) + 3) / sc.T = (Fintype.card σ : ℝ) * sc.T⁻¹ + 3 * sc.T⁻¹ := by
    rw [div_eq_mul_inv]; ring
  have f4 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ Real.sqrt (Fintype.card σ : ℝ) * (o₁ sc / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) hSqrtEqSqrtNonneg_2
  have f5 : Real.sqrt (Fintype.card σ : ℝ) * o₁ sc ≤ Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt (o₁ sc) :=
    mul_le_mul_of_nonneg_left hSqrtEqBy_45 hSqrtEqSqrtNonneg_2
  have pairIdentity_2 : Real.sqrt (o₁ sc) ≤ Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt (o₁ sc) :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) hOneLeSM
  have valueEqZero_24 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) * η ^ (1 / 4 : ℝ) :=
    mul_nonneg hSqrtEqSqrtNonneg_2 (Real.rpow_nonneg hH.hValuePos_2.le _)
  have hPowLeT : (1 : ℝ) ≤ Θ ^ spanBoundSubmodule := one_le_pow₀ (by linarith)
  have subgroupRelFderivIdentity : Θ ^ spanBoundSubmodule + 2 ≤ Θ ^ (spanBoundSubmodule + 2) := by
    have hPowEqLeTrans_24 : 9 ≤ Θ ^ 2 := by have := mul_le_mul hPowEqLeTrans hPowEqLeTrans (by norm_num) (by linarith); rw [sq]; linarith
    have := mul_le_mul_of_nonneg_left hPowEqLeTrans_24 (by linarith : (0 : ℝ) ≤ Θ ^ spanBoundSubmodule)
    rw [pow_add]; linarith
  have subgroupRelFderivIdentity_2 := mul_le_mul_of_nonneg_right subgroupRelFderivIdentity hAevalGtElim
  have mulOneMonomialIdentityGt : (10 : ℝ) / t = 10 * (t : ℝ)⁻¹ := div_eq_mul_inv _ _
  have hRInProof_5 := hOneLeLog_2
  have hId' := hId
  have hC : Real.sqrt (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_148 e h η lam A f))) -
      (ε + Θ ^ (spanBoundSubmodule + 2) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc))) * Real.sqrt (Fintype.card σ : ℝ) ≤
      radius ((aevalEqAlgebraMap hH.inj pt t R' (fun v => e.famBox_2 (ν v) s.y)).Y X₀) - (3 * (o + 3 * realInProof_39) + 5 * (t : ℝ)⁻¹) := by
    rw [ho'] at hRInProof_5
    rw [mulOneMonomialIdentityGt] at hRInProof_5
    rw [f3Impl] at hRInProof_5
    linarith only [hSqrtBound_14, hc2Impl, hId', hc1, hRInProof_5, hNlt, transcendentalAlgebraMap_9, f1, f2, powBoundCardGtMap, hCardEqBy_138, f4, f5, pairIdentity_2, valueEqZero_24, subgroupRelFderivIdentity_2, ho, hδr, hAlgOfSizeIdentity,
      habs, hmarkedImpl, hSqrtEqBy_45, hOneDivPosIdentity_3, hRInProof_3, hUnfoldIdentity_18]
  have hLamNonneg_2 : 0 ≤ lam := by rw [hH.univIdentity]; positivity
  have hfin := mul_le_mul_of_nonneg_left hC hLamNonneg_2
  have hLogEqLogNonneg_7 : ∀ N : ℝ, lam * N = (k : ℝ) * t * N := fun N => by rw [hH.univIdentity]
  have hl1Impl := hLogEqLogNonneg_7 (radius ((aevalEqAlgebraMap hH.inj pt t R' (fun v => e.famBox_2 (ν v) s.y)).Y X₀))
  have hl2Impl : lam * (3 * (o + 3 * realInProof_39) + 5 * (t : ℝ)⁻¹) = (k : ℝ) * (3 * (t * (o + 3 * realInProof_39)) + 5) := by
    rw [hH.univIdentity]; linear_combination (5 * (k : ℝ)) * httImpl
  refine ⟨hMvPolynomialIdentity_91, ?_⟩
  linarith only [hfin, hl1Impl, hl2Impl, hfeq, hSLeUniv, hdist, hsum, hInjBound]

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition
