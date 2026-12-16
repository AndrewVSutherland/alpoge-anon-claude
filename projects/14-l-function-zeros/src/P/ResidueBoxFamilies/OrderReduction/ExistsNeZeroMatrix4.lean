module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.ResidueBoxFamilies.OrderReduction.ArtinLSeries2
public import P.ResidueBoxFamilies.OrderReduction.SqrtBound2
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroMatrix
public import P.ResidueBoxFamilies.OrderReduction.ExistsLogSqrt
public import P.ResidueBoxFamilies.OrderReduction.SupportMonomialLeLog
public import P.ResidueBoxFamilies.OrderReduction.ErrNonneg
public import P.RationalPointApproximation.TruncationBounds.SqrtBound
public import P.ResidueBoxFamilies.OrderReduction.RationalPointSqrt
public import P.RationalPointApproximation.FamilyOperations.CastFin
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.MatrixLeStep

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

set_option maxHeartbeats 800000 in
theorem existsNeZeroMatrix_15 (hS : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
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
    FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → realInProof_39 ≤ (sc.T)⁻¹ → R + 600 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + matrixLog_4 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 →
    Real.log S₁ ≤ Θ → 1 ≤ Fintype.card σ → (∀ v v', (a : ℤ) * (ν v - ν v') + 1 ≠ 0) →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.matrixInProof_10 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : mvPolynomialInProof_2 w sc h η (matrixInProof_118 A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ), AlgNumberFieldDegPadicValNatData a ν Hn wi ∧
        (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤ R' ∧
        (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6) ∧
        RationalPointInProof (e.famBox_7 hH.inj wi t R' hH.completionIdentityGt s.y) (R + 600 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁)
          (D + matrixLog_4 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S)
          (o + 50 * realInProof_39 + 10 / t) := by
  classical
  obtain ⟨mvPolynomialBound, linkInProof_4⟩ := EtaleCoordinatesGenusCondition.powLeLog_29 hS
  obtain ⟨cN, submoduleCondition_69⟩ := EtaleCoordinatesGenusCondition.existsNeZeroMatrix_18 hS
  obtain ⟨IsDomainHenselianLocalRingCondition, fieldRangeInProof_4⟩ := EtaleCoordinatesGenusCondition.errNonneg
  obtain ⟨cUImpl, hquotInProof_2⟩ := EtaleCoordinatesGenusCondition.existsLogSqrt IsDomainHenselianLocalRingCondition mvPolynomialBound cN
  refine ⟨max (max mvPolynomialBound cN) (max cUImpl 1), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl rInProof_4 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t D R o ε S S₁ realInProof_39
    hH hMaxEqBy_2 tendstoFilter_6 hSup hLogEqBy_15 hLogLeU hfl hz1Impl cardInProof_128 hMBound_6 submoduleFrame_36 hRBound_2 submoduleFrame_37 hr hδr hRS submoduleFrame_2 hD0 hDS submoduleFrame_38 hM1 elimNode hONonneg_2 hPrimrecSuccIdentity hε0 hSubMemPow
    conjInProof_134 hLogBoundIdentity_2 mvPolynomialInProof_1059 hAddLeFoldl extInProof s
  set c := max (max mvPolynomialBound cN) (max cUImpl 1) with hc
  have hcCImpl : mvPolynomialBound ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have cardInProof_126 : cN ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcU : cUImpl ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  letI : Fintype rInProof_4 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  haveI : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hH.subfieldIdentity_2.1
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hLogBound_37 : 100 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hT0Impl]
    refine le_trans ?_ hT
    have h3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 100 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 100
      _ ≤ 10 ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith [hMaxEqBy_2.logBound_22]
  have hScEqHT_2 : 1 ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
  have ht1Impl : (1 : ℝ) ≤ t := le_trans hScEqHT_2 tendstoFilter_6
  have ht0Impl : (0 : ℝ) < t := by linarith
  have listHeightLog : 0 ≤ h := by linarith [hMaxEqBy_2.maxBound]
  have hLamEqDivLeSelf : lam = k * (t : ℝ) := hH.univIdentity
  have hk3 : 3 ≤ k := hH.powLeCur
  have hk0Impl : 0 < k := by omega
  have expInProof_148 : 16 * h ≤ k * (t : ℝ) := hLamEqDivLeSelf ▸ hH.powBoundInProof_15
  have hValueNonneg : 0 ≤ realInProof_39 := le_trans (one_div_nonneg.2 (by linarith [hr.hPowBound_6])) hr.hLe_9
  have hLogEqLeTrans : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le (by linarith [hr.hPowBound_6])]
    linarith [Real.exp_one_lt_d9, hr.hPowBound_6]
  have hS0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.hPowLeS])
  have hv0Impl : (0 : ℕ) < k := hk0Impl
  have hOneLeHn : 1 ≤ Hn := by
    have h1 := hH.nodes ⟨0, hv0Impl⟩
    have : (1 : ℝ) ≤ ν ⟨0, hv0Impl⟩ := by exact_mod_cast h1.1
    linarith [h1.2]
  have hValueNonneg_85 : 0 ≤ o₁ sc := by unfold o₁ ResidueFamilyEstimates.oneInProof; positivity
  have hByIdentity_405 : o₁ sc ≤ 1 := by
    unfold o₁ ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (neg_nonpos.2 (by positivity))
  have hA1 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.rBound_4
  have hA2 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.powBoundInProof_5
  have hValueNonneg_71 : 0 ≤ ∑ π, ((MatrixInProof.matrixInProof_42 (f (e.up π))).wt η m k₀ k₁ - (MatrixInProof.matrixInProof_42 (f (e.lo π))).wt η m k₀ k₁) := by
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold MatrixInProof.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun kkImpl _ => ?_
    have hd : 0 ≤ Real.exp ((kkImpl + 1) * η) - Real.exp (kkImpl * η) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith [hH.hValuePos_2]))
    refine mul_le_mul_of_nonneg_right ?_ hd
    have hplImpl := (hH.finsuppEqAdd π kkImpl).1
    by_cases h1 : j < f (e.lo π) kkImpl
    · have h2 : j < f (e.up π) kkImpl := lt_of_lt_of_le h1 hplImpl
      simp [MatrixInProof.matrixInProof_42, h1, h2]
    · simp [MatrixInProof.matrixInProof_42, h1]
  have ha1Impl : 1 ≤ a := hH.completionIdentityGt.1
  have hLogEqLogNonneg_137 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha1Impl)
  have hSqrtEqMulNonneg : 0 ≤ Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ := by positivity
  have locInProof_62 : 0 ≤ matrixLog_4 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t := by
    unfold matrixLog_4
    refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) listHeightLog) hValueNonneg_71) hLogEqLogNonneg_137) ?_
    have hLamNonneg_2 : 0 ≤ lam := by rw [hLamEqDivLeSelf]; positivity
    have : 0 ≤ Real.sqrt (k * lam * h * ϖ) := Real.sqrt_nonneg _
    have h6Impl : 0 ≤ sc.T ^ (-(1 / 300 : ℝ)) := by positivity
    have hPowLeT : 0 ≤ Θ ^ c := by positivity
    have hLe_72 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.hValuePos_2.le _
    have : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
      mul_nonneg hLamNonneg_2 (by positivity)
    positivity
  have hLogEqMulNonneg_14 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hS0
  have hSqrt_26 : R ≤ S₁ / 2 := by linarith
  have hPowIdentity_242 : D ≤ S / 10 ^ 10 := by linarith
  have hR0Impl : 0 ≤ R := by
    obtain ⟨X₁, -, -, hX₁, -⟩ := finsuppIdentity (Box q) ∅
    obtain ⟨y', hy', -⟩ := s.rat X₁ hX₁
    exact ArithmeticProofFramework.ResidueGeometry.StepCondition.valueNonneg_3 hy'.range (ArithmeticProofFramework.ResidueGeometry.subEqOne _)
  have hByIdentity_68 : η ≤ 1 / 100 := by
    refine le_trans hMaxEqBy_2.hLe_3 ?_
    have : Θ ^ (-(c : ℝ)) ≤ Θ ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by have lamInProof_88 : (1 : ℝ) ≤ c := (by exact_mod_cast hc1); linarith)
    rw [Real.rpow_neg_one] at this
    have : Θ⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [hMaxEqBy_2.logBound_22])
    linarith
  obtain ⟨X₀, -, -, hValuationIdentity_3, -⟩ := finsuppIdentity (Box q) ∅
  obtain ⟨D', onePointInfty_2, hOrdNonneg, hcmp⟩ := linkInProof_4 c hcCImpl hH hMaxEqBy_2 tendstoFilter_6 hSup (fun α => (hLogBoundIdentity_2 α).1) mvPolynomialInProof_1059 hAddLeFoldl extInProof
    (fun α => (hfl α).2.1) submoduleFrame_36 hMBound_6 submoduleFrame_37 s X₀ hValuationIdentity_3
  obtain ⟨b, R₀, hb1, finiteIndexInProof_16, realInProof_107, realInProof_110, hLogBoundMaxBound, hfin⟩ := hquotInProof_2 c hcU (D := D) hLogBound_37 hMaxEqBy_2.logBound_22 hMaxEqBy_2.hPowBound_10 hMaxEqBy_2.maxBound tendstoFilter_6
    hH.wLeV expInProof_148 hk3 hH.submoduleMatrixBound hMaxEqBy_2.hPowBound_8 hMaxEqBy_2.hLe_3 hH.powBoundInProof_9 hH.mulBoundInProof_18 hH.hValueNonneg_7 hH.hPowEqLog_2 conjInProof_134 hONonneg_2 hPrimrecSuccIdentity hValueNonneg hδr hε0 hSubMemPow
    hM1 cardInProof_128 hz1Impl submoduleFrame_36 hMBound_6 hR0Impl hRBound_2 hLogEqLeTrans submoduleFrame_38 hOneLeHn submoduleFrame_37 hValueNonneg_85 hByIdentity_405 hA1 hA2 hValueNonneg_71 ha1Impl hH.leSupMemUnivLe
  have hR' : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * realInProof_39) + 4 ≤ R₀ := by
    have ho' : o ≤ 1 := le_trans hPrimrecSuccIdentity (Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num))
    have hLe_2 : realInProof_39 ≤ 1 / 10 := le_trans hδr (by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT))
    have hto : (t : ℝ) * (o + 3 * realInProof_39) ≤ (t : ℝ) * (13 / 10) := mul_le_mul_of_nonneg_left (by linarith) ht0Impl.le
    have key : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * realInProof_39) + 4 =
        (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 5) + ((t : ℝ) * (o + 3 * realInProof_39) + 4 - 5 * t) := by
      ring
    have h10Impl : (10 : ℝ) ≤ sc.T :=
      le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT
    have hLeTransIdentity_27 : (10 : ℝ) ≤ t := le_trans (le_trans h10Impl (le_self_pow₀ coefficientNormInProof (by omega))) tendstoFilter_6
    rw [key]
    linarith
  obtain ⟨mvPolynomialInProof_7, hz, hEmptyVal, hDz, hDistStrictBound, hPolynomialMembership⟩ := EtaleCoordinatesGenusCondition.supportMonomialLeLog_2 e hk0Impl hH.inj ht1Impl hr (fun α => (hfl α).2.1) hz1Impl submoduleFrame_2 hSqrt_26
    hPowIdentity_242 s.rat hR' X₀ hValuationIdentity_3
  obtain ⟨hLamBound_3, existsCongr⟩ := submoduleCondition_69 c cardInProof_126 hH hMaxEqBy_2 tendstoFilter_6 hSup hLogEqBy_15 hLogLeU hfl hz1Impl cardInProof_128 hMBound_6 submoduleFrame_36 hRBound_2 submoduleFrame_37 hr hδr hSqrt_26 submoduleFrame_2 hPowIdentity_242 submoduleFrame_38 hM1
    elimNode hONonneg_2 hPrimrecSuccIdentity hε0 hSubMemPow hLogBoundIdentity_2 mvPolynomialInProof_1059 hAddLeFoldl extInProof s R₀ realInProof_107 realInProof_110 X₀ hValuationIdentity_3 mvPolynomialInProof_7 hz hDistStrictBound
  obtain ⟨hG1Impl, hG2Impl, hG3, subgroupInProof_13⟩ := EtaleCoordinatesGenusCondition.sqrtBound_44 hH hByIdentity_68
  have hk2Impl : 2 ≤ k := by omega
  have hByIdentity_736 : (5 : ℝ) ≤ R₀ := by
    have hX : 0 ≤ R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5 := by linarith [hSqrtEqMulNonneg]
    have h1 : (1 : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤
        (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) :=
      mul_le_mul_of_nonneg_right ht1Impl hX
    linarith
  have hOneBound_53 : 1 ≤ R₀ := by
    have : (1 : ℝ) ≤ R₀ := by linarith
    exact_mod_cast this
  let F : NodeInterpolation.NodeInjInjectiveNodeData w.A k :=
    { E := castFin (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hH.inj) mvPolynomialInProof_7 R₀ hz hEmptyVal
        (Finset.univ.sup fun v => maxEntryNatAbs (matrixInProof_13 (ν v)))
        (fun v => Finset.le_sup (f := fun v => maxEntryNatAbs (matrixInProof_13 (ν v))) (Finset.mem_univ v))
      node := ν
      inj := hH.inj
      hZModIdentity_3 := fun _ => rfl
      intermediateFieldFrame := R₀
      hOneBound_6 := hOneBound_53
      arrIdentityIdentity := fun _ => rfl
      two_le := hk2Impl }
  have hPowEqPolynomial_2 : ∀ v, BinaryForms.onePointMatrix (F.E.g v) = ((ν v : ℚ), (1 : ℚ)) := by
    intro v
    show (-(intMatrixCast ℚ (matrixInProof_13 (ν v)) 0 1), intMatrixCast ℚ (matrixInProof_13 (ν v)) 0 0) = _
    rw [matrixIdentity_272, matrixIdentity_272]
    simp [matrixInProof_13]
  have hPowBound_99 : 2 ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
    apply Nat.le_floor
    have h2 : ((2 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have h4 : (2 : ℝ) ^ (100 : ℝ) = 2 ^ (100 : ℕ) := by norm_cast
      rw [h4]
      exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100)
        (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 5000)) hT)
    have h3 : ((2 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h3] at h2
    exact_mod_cast h2
  have hUnfoldIdentity_2 : 0 ≤ EtaleCoordinatesGenusCondition.artinLSeries_47 mvPolynomialBound Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T := by
    unfold EtaleCoordinatesGenusCondition.artinLSeries_47
    have hValueNeZero_16 := hH.hValueNonneg_7
    have a1 : 0 ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) * h * t * ϖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) listHeightLog) (NNReal.coe_nonneg t)) hValueNeZero_16
    have a2 : 0 ≤ (Fintype.card σ : ℝ) * (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    have a3 : 0 ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (t : ℝ) ^ 2 / sc.T := div_nonneg (by positivity) hT0Impl.le
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)) (by linarith [sq_nonneg h])
  have hSqrtNonneg : 0 ≤ ((t : ℝ) * (o + 3 * realInProof_39) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (EtaleCoordinatesGenusCondition.artinLSeries_47 mvPolynomialBound Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) := by
    have hValueNeZero_16 := hH.hValueNonneg_7
    have b1Impl : 0 ≤ (t : ℝ) * (o + 3 * realInProof_39) := mul_nonneg ht0Impl.le (by linarith)
    have b2Impl : 0 ≤ (t : ℝ) * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) := by
      have := div_nonneg (by norm_num : (0 : ℝ) ≤ 20) hT0Impl.le
      exact mul_nonneg (mul_nonneg ht0Impl.le (by linarith)) (Real.sqrt_nonneg _)
    have b3Impl : 0 ≤ Real.sqrt (EtaleCoordinatesGenusCondition.artinLSeries_47 mvPolynomialBound Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hdist : ∀ v, dist (F.E.z v) (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.saturatedFiltration.fiber (BinaryForms.onePointMatrix (F.E.g v))) ≤ ((t : ℝ) * (o + 3 * realInProof_39) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (EtaleCoordinatesGenusCondition.artinLSeries_47 mvPolynomialBound Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) := by
    intro v
    rw [hPowEqPolynomial_2 v]
    have h0 := dist_triangle (mvPolynomialInProof_7 v) (t • (e.famBox_2 (ν v) s.y).Y X₀)
      (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.saturatedFiltration.fiber ((ν v : ℚ), (1 : ℚ)))
    have h1 := hDistStrictBound v
    have h2 := hcmp v
    show dist (mvPolynomialInProof_7 v) _ ≤ _
    linarith
  have hHc : 1 ≤ ⌈Hn⌉₊ := by
    have : (1 : ℝ) ≤ (⌈Hn⌉₊ : ℝ) := le_trans hOneLeHn (Nat.le_ceil Hn)
    exact_mod_cast this
  have hNodeEqBy : ∀ v, |F.node v| ≤ ((⌈Hn⌉₊ : ℕ) : ℤ) := by
    intro v
    have h1 := hH.nodes v
    have h2 : ((ν v : ℤ) : ℝ) ≤ ((⌈Hn⌉₊ : ℕ) : ℝ) := le_trans h1.2 (Nat.le_ceil Hn)
    show |ν v| ≤ _
    rw [abs_of_nonneg (by linarith [h1.1] : (0 : ℤ) ≤ ν v)]
    exact_mod_cast h2
  obtain ⟨sigmaInProof, hw⟩ := fieldRangeInProof_4 w.A w.d k F a ⌈Hn⌉₊ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ D' b (EtaleCoordinatesGenusCondition.artinLSeries_47 mvPolynomialBound Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) ((t : ℝ) * (o + 3 * realInProof_39) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (EtaleCoordinatesGenusCondition.artinLSeries_47 mvPolynomialBound Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) ha1Impl hHc hNodeEqBy
    (fun w' v => elimNode w' v) hPowBound_99 hb1 (dvd_mul_of_dvd_right finiteIndexInProof_16 2) (fun v => by rw [hPowEqPolynomial_2 v]; exact onePointInfty_2 v)
    hSqrtNonneg hUnfoldIdentity_2 hdist hOrdNonneg
  have hbasisInr := EtaleCoordinatesGenusCondition.sqrtBound_10 F (ϱ := (t : ℝ) * (Real.sqrt (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_118 A f))) + (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ))) hLamBound_3
  have boundedDegree_140 : ∑ v, w.d.D (mvPolynomialInProof_7 v) ≤ k * t * (D + S₁ ^ 6 * Real.log S) := by
    calc ∑ v, w.d.D (mvPolynomialInProof_7 v) ≤ ∑ _v : Fin k, (t : ℝ) * (D + S₁ ^ 6 * Real.log S) :=
          Finset.sum_le_sum fun v _ => hDz v
      _ = k * t * (D + S₁ ^ 6 * Real.log S) := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hfin' := hfin (∑ v, w.d.D (mvPolynomialInProof_7 v)) F.endInProof (radius (F.E.saturatedFiltration.fiber ((1 : ℚ), 0))) (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_118 A f))) (BoxTileEstimates.rangeIoi_4 sc.n (ofApply h η (matrixInProof_148 e h η lam A f)))
    (S₁ ^ 6 * Real.log S) boundedDegree_140 hbasisInr (valueNonneg _) (by rw [← hLamEqDivLeSelf]; exact existsCongr) hG1Impl hG2Impl hG3 (by rw [← hLamEqDivLeSelf]; exact subgroupInProof_13)
  have zeroLeCardDistinct : (0 : ℝ) < k * t := mul_pos (by exact_mod_cast hk0Impl) ht0Impl
  have hWLeD : w.d.D (F.E.ringHomBound (((F.mvPolynomialEqAeval a sigmaInProof).1 : ℚ), ((F.mvPolynomialEqAeval a sigmaInProof).2 : ℚ))) / (k * t) ≤
      D + S₁ ^ 6 * Real.log S + matrixLog_4 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t := by
    refine le_trans ((div_le_div_iff_of_pos_right zeroLeCardDistinct).2 hw) (le_trans hfin' (le_of_eq ?_))
    unfold matrixLog_4
    rw [hLamEqDivLeSelf]
    ring
  have hcop : IsCoprime ((a : ℤ) * ν sigmaInProof + 1) (a : ℤ) := ⟨1, -ν sigmaInProof, by ring⟩
  have hMatrixDistinct_14 : ∀ v, matrixInProof_13 (ν v) 0 0 * ((a : ℤ) * ν sigmaInProof + 1) + matrixInProof_13 (ν v) 0 1 * (a : ℤ) ≠ 0 := by
    intro v hc
    apply elimNode sigmaInProof v
    simp [matrixInProof_13] at hc
    linear_combination hc
  have hOnePointEqGam : (dataInProof hH.inj mvPolynomialInProof_7 R₀ hz).saturatedFiltration.fiber ((((a : ℤ) * ν sigmaInProof + 1 : ℤ) : ℚ), ((a : ℤ) : ℚ)) =
      F.E.ringHomBound (((F.mvPolynomialEqAeval a sigmaInProof).1 : ℚ), ((F.mvPolynomialEqAeval a sigmaInProof).2 : ℚ)) :=
    BinaryForms.Data.stepIdentityUnusedVariablesEq _ (zeroNeOneMatrix (existsIsUnitFactorial := fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v))
      (pairwiseNeOnePoint hH.inj) (p := ((a : ℤ) * ν sigmaInProof + 1, (a : ℤ))) hcop hMatrixDistinct_14 mvPolynomialInProof_7 R₀ hz)
  have scaleInProof_5 : GcdCondition ν ((a : ℤ) * ν sigmaInProof + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.mp hcop, fun v hc => elimNode sigmaInProof v ?_⟩
    dsimp only at hc
    linear_combination hc
  have hRangeIdentity_23 := hPolynomialMembership ((a : ℤ) * ν sigmaInProof + 1, (a : ℤ)) scaleInProof_5
  have houseCoeff : RationalPointInProof (aevalEqAlgebraMap hH.inj ((a : ℤ) * ν sigmaInProof + 1, (a : ℤ)) t R₀ fun v => e.famBox_2 (ν v) s.y)
      (R + 300 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁)
      (D + S₁ ^ 6 * Real.log S + matrixLog_4 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t) (o + 3 * realInProof_39 + 10 / t) :=
    rationalPoint hRangeIdentity_23 (by linarith [hLogBoundMaxBound])
      ((congrArg (fun x => w.d.D x / ((k : ℝ) * t)) hOnePointEqGam).trans_le hWLeD) le_rfl
  have onePointData := EtaleCoordinatesGenusCondition.rationalPointSqrt e hH.completionIdentityGt hH.leSupMemUnivLe hH.inj (ν sigmaInProof) hr (fun α => (hfl α).2.2) hz1Impl submoduleFrame_2 hM1
    (by linarith [hRS, hr.hPowBound_6]) (by linarith [hDS, hLogEqMulNonneg_14, hr.hPowLeS]) houseCoeff
  refine ⟨ν sigmaInProof, R₀, ⟨by linarith [(hH.nodes sigmaInProof).1], (hH.nodes sigmaInProof).2, fun v => elimNode sigmaInProof v⟩, realInProof_107, realInProof_110, ?_⟩
  exact rationalPoint onePointData (by linarith) (by linarith [hLogEqMulNonneg_14]) (by linarith [hValueNonneg])

end ArtinLSeries.BoxShearEstimates
