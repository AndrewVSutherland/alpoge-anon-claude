module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.SaturatedSystems.ExistsLogExp5
public import P.BoxTileEstimates.SaturatedSystems.ExistsLogExp
public import P.BoxTileEstimates.SaturatedSystems.RationalPointFromBlocks
public import P.BoxTileEstimates.SaturatedSystems.TransitionMap
public import P.BoxTileEstimates.SaturatedSystems.ZModGtCone
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition
public import P.BoxTileEstimates.SaturatedSystems.SysOnePoint
public import P.BoxTileEstimates.SaturatedSystems.IsSaturatedPolynomial2
public import P.BoxTileEstimates.SaturatedSystems.PowBound
public import P.BoxTileEstimates.SaturatedSystems.NeZeroLeLog2
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

set_option maxHeartbeats 800000 in
theorem existsLogExp_6 (hTS : CoefficientNets.ArtinLSeriesCondition) (hdropHyp : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ C c : ℕ, 1 ≤ C ∧ ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.EvalGtNcardCondition (Θ ^ (-(A : ℝ))) fun P =>
        ∀ E : MixedSampleSpace → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
          dist (coreInProof (w := w) sc.n ϖ r 0 g f P E) (coreInProof_17 (w := w) sc.n (IsSaturatedImpl.matrixInProof_55 r (rangeInProof_7 g f)) P E) ≤
            Θ ^ (-(A : ℝ)) := by
  obtain ⟨countablePolynomial, coneInProof_46⟩ := existsLogExp_8 hTS hdropHyp
  obtain ⟨cS, depInProof_133⟩ := existsLogExp
  refine ⟨countablePolynomial + cS, fun ce hce A => ?_⟩
  obtain ⟨affineHeightIdeal, hCommIdentity, hConeSys⟩ := coneInProof_46 ce (by omega) (2 * A + 10)
  obtain ⟨cF, hF⟩ := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hdropHyp ce
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = hCommIdentity + cS + cF + (10000 + 20 * ce) + 2000000 + 1000 * (cF + 31) +
      729 * (2 * A + 10) := ⟨_, rfl⟩
  refine ⟨affineHeightIdeal + 1, c, by omega, ?_⟩
  intro w sc g invLeInv hStepIdentity_2 hExpLeMul_5 hByIdentity hPowEqPowLePowRight he Θ r hr1 hrn realInProof_61 hΘ hPowBound_3 logInProof_151 hNeZeroIffExists_11 hη ϖ i₀ hi₀ hLeTransIdentity_34 hϖ f hfnImpl hf
  rcases sc.ω.S.eq_empty_or_nonempty with hS | ⟨P₀, hP₀⟩
  · refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.arithmeticInProof_4 sc.ω (Q := fun _ => False) fun P hP => ?_)
      (Real.rpow_nonneg (by linarith) _) fun _ _ h => h.elim
    rw [hS] at hP
    exact absurd hP (Finset.notMem_empty P)
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < sc.T := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := coefficientNormInProof.trans sc.maxBound
  have hScEqLeTrans : (100 : ℝ) ≤ sc.G := sc.tEqLeSelfPowLe.trans sc.maxBound
  obtain ⟨-, hexpImpl, hPowBound_72, hLoBound_3, -, -, -, -⟩ := id hStepIdentity_2
  have filterInProof_54 : 0 < g.β := g.hValuePos
  have hBBound_7 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans hPowBound_72
  have hTT : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right sc.tEqLeSelfPowLe hT0Impl.le
  have hLeTransIdentity_39 : 100 ≤ g.β := by linarith [sc.tEqLeSelfPowLe]
  have hMulEqLeMulOfOneLeRight_9 : 100 ≤ g.β * sc.T := hLeTransIdentity_39.trans (le_mul_of_one_le_right filterInProof_54.le coefficientNormInProof)
  have hMulEqLeMulOfOneLeLeft_2 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hT0Impl.le (by linarith)
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have hPowEqBy_4 : 10 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hPowEqPowLePowRight_53 : (g.β * sc.T) ^ 2 ≤ sc.lo := (pow_le_pow_right₀ hBaseIdentity_4 (by omega)).trans hLoBound_3
  have hBaseIdentity_6 : g.β * sc.T ≤ sc.G :=
    (le_self_pow₀ hBaseIdentity_4 (by omega : c ≠ 0)).trans hExpLeMul_5
  have hLeSelfPowIdentity_2 : Θ ≤ sc.T := (le_self_pow₀ hOneStrictBound_2 (by omega)).trans hPowBound_3
  have hILeK : i₀ ≤ g.K := by omega
  have hWithZeroIdentity : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
  have hExpEqExpLeExp : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hILeK) g.hValuePos_2.le)) hexpImpl
  have effectiveForm_25 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right filterInProof_54.le hWithZeroIdentity
  have hExpEqMulLeMulOfNonnegLeft : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hExpEqExpLeExp filterInProof_54.le
  have hLe_57 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have realInProof_86 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith
  have hNNRealIdentity_2 : (0 : ℝ) < ϖ := by linarith
  have hValueNeZero_16 : 0 < ϖ := by exact_mod_cast hNNRealIdentity_2
  have hMemFilterIdentity_7 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) ∧ r < (P : ℕ) ∧ 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ) ∧
      ((P : ℕ) : ℝ) ≤ sc.Y := by
    intro P hP
    have hw := sc.existsComputableEffectiveCase P hP
    have h4 : 4 * (ϖ : ℝ) < sc.lo := by rw [hϖ]; linarith
    have hrlImpl : (r : ℝ) < sc.lo := by linarith
    have h7 : (7 : ℝ) ≤ sc.lo := by linarith
    refine ⟨by exact_mod_cast h7.trans hw.1, by exact_mod_cast hrlImpl.trans_le hw.1, by linarith [hw.1], hw.2⟩
  have hPowEqPowLtOne : (7 : ℝ) ≤ sc.Y := by
    have h := hMemFilterIdentity_7 P₀ hP₀
    have : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h.1
    linarith [h.2.2.2]
  have hHahnSeriesIdentity : (1 : ℝ) ≤ sc.Y := by linarith
  have hSqrtBound_2 : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ hHahnSeriesIdentity
  have hLLeY : 0 ≤ Real.log sc.Y := Real.log_nonneg hHahnSeriesIdentity
  have hLogEqMulNonneg_19 : 0 ≤ sc.n * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) hLLeY
  have hLogEqLogNonneg_112 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg hBaseIdentity_4
  have hValueNonneg_58 : sc.Y ^ sc.n ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hSqrtBound_2)
  have hPowEqPowPos_3 : g.β * sc.T ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hBaseIdentity_4)
  have hl2Impl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have oneLeExpExp : ∀ k m : ℕ, 0 < m → k * m ≤ c → Θ ^ k ≤ sc.T ^ (1 / (m : ℝ)) := fun k m hm injRingHom =>
    ArrowCongrApplyProdCongrApplyTheory.powBoundInProof_228 hOneStrictBound_2 hPowBound_3 (by exact_mod_cast hm) (by exact_mod_cast injRingHom)
  have hTBound_3 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := oneLeExpExp 2 1000 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have hPowEqMulLeMulOfNonnegRight_18 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ hFrameIdentity_4.le
  have hcF : cF ≤ c := by omega
  have hLogEqLogPow_3 : Real.log (sc.Y ^ sc.n) ≤ Θ := by rw [Real.log_pow]; exact logInProof_151
  have hPolynomialIdentity_36 : Θ ^ (cF + 31) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := oneLeExpExp (cF + 31) 1000 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  obtain ⟨q, q', hq0Impl, hCastPosIdentity_2, hMulEqLinearCombination, hYDvdQ, hLogIdentity_213, hLogIdentity_15, hPowEqBy_51⟩ := ArrowCongrApplyProdCongrApplyTheory.neZeroLeLog_2 (r := r) (c := cF) hSqrtBound_2
    hLogEqLogPow_3 hMulEqLeMulOfOneLeRight_9 hNeZeroIffExists_11 coefficientNormInProof hMulEqLeMulOfOneLeLeft_2 realInProof_61 hΘ hPolynomialIdentity_36 filterInProof_54 rfl invLeInv.1.2
  haveI : NeZero q := ⟨hq0Impl.ne'⟩
  haveI : NeZero q' := ⟨hCastPosIdentity_2.ne'⟩
  have hLogEqBy_112 : Real.log q ≤ sc.T := by
    have hLogEqLogNonneg_50 : 0 ≤ Real.log q' := Real.log_nonneg (Nat.one_le_cast.2 hCastPosIdentity_2)
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  set R : ℕ := ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊ with hInsertNotMem
  have realInProof_107 : (ϖ : ℝ) * sc.G ^ 2 ≤ R := Nat.le_ceil _
  have realInProof_110 : (R : ℝ) ≤ sc.G ^ 4 := by
    have h1 : (R : ℝ) < (ϖ : ℝ) * sc.G ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right realInProof_86 (sq_nonneg _)
    have h3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ hG1Impl
    have h4 : 100 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right hScEqLeTrans (by linarith)
    have e1 : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
    have e2 : sc.G * sc.G ^ 3 = sc.G ^ 4 := by ring
    linarith
  obtain ⟨J⟩ := hF w sc g (SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hStepIdentity_2 coefficientNormInProof hcF) ((pow_le_pow_right₀ hBaseIdentity_4 hcF).trans hExpLeMul_5) he invLeInv.1.2
    (rangeIndicator_2 g f) q (ArtinLSeries.SomeEqIffExistsFinSuccTheory.measurableConditionRangeIndicator g f hfnImpl) (ArrowCongrApplyProdCongrApplyTheory.unfoldSumCongr_2 g f)
    (ArrowCongrApplyProdCongrApplyTheory.oneBound_39 g f) hYDvdQ hLogEqBy_112
  have hcSImpl : cS ≤ c := by omega
  have hsh := depInProof_133 w sc g (ParWidthFactorialBoundTestData.mono (by omega) invLeInv) ((pow_le_pow_right₀ hBaseIdentity_4 hcSImpl).trans hExpLeMul_5) hByIdentity
    ((pow_le_pow_right₀ hG1Impl hcSImpl).trans hPowEqPowLePowRight) Θ r r 0 hr1 (by simp) hrn realInProof_61 hΘ ((pow_le_pow_right₀ hOneStrictBound_2 hcSImpl).trans hPowBound_3)
    logInProof_151 hNeZeroIffExists_11 hη ϖ i₀ hLeTransIdentity_34 hϖ f hfnImpl hf R realInProof_107 realInProof_110 q q' hMulEqLinearCombination hLogIdentity_213 hPowEqBy_51 J
  have hPowEqLeTrans_57 : sc.G ^ 100 ≤ sc.ω.Λ := (pow_le_pow_right₀ hG1Impl (by omega)).trans hPowEqPowLePowRight
  have hmkImpl : (r : ℝ) + ((0 : ℕ) : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have negYInProof : (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 ≤ (q : ℝ) :=
    le_trans (le_of_eq (by ring)) hMulEqLinearCombination
  have logHeightLeNum := (coeffConditionBound (w := w) hByIdentity hmkImpl (ArtinLSeries.SomeEqIffExistsFinSuccTheory.measurableConditionRangeIndicator g f hfnImpl)
    (ArrowCongrApplyProdCongrApplyTheory.oneBound_39 g f) J negYInProof hLogIdentity_213 hPowEqBy_51 hPowEqLeTrans_57 hLe_57 realInProof_86 realInProof_107 realInProof_110).1
  have hAddNonneg_2 : 10 * ResidueFamilyEstimates.oneInProof sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) := by
    unfold ResidueFamilyEstimates.oneInProof
    exact ArrowCongrApplyProdCongrApplyTheory.powBoundInProof_686 hByIdentity.1
  have hZT : (100 * Θ) ^ 1000000 ≤ sc.T := by
    calc (100 * Θ) ^ 1000000 ≤ (Θ ^ 2) ^ 1000000 := pow_le_pow_left₀ (by positivity) hPowEqMulLeMulOfNonnegRight_18 _
      _ = Θ ^ 2000000 := by rw [← pow_mul]
      _ ≤ Θ ^ c := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
      _ ≤ sc.T := hPowBound_3
  have hτ' : 0 < sc.τ / sc.T := div_pos sc.valuePos_2 hT0Impl
  have tendstoAtTop_25 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.valuePos_2.le coefficientNormInProof
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ 100 * Θ := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hMapDivIdentity_2 : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * q' := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hT0Impl]
    linarith
  have hPowEqPowLePowRight_15 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := (pow_le_pow_right₀ hG1Impl (by omega)).trans hPowEqPowLePowRight
  have M2 := ContainsSpecialLinearImpl.polynomialIffLeAdd hByIdentity he hPowEqPowLePowRight_15 (by linarith : (100 : ℝ) ≤ 100 * Θ) hZT (by linarith) hτ' tendstoAtTop_25 hcard
    (q := fun _ : Unit × Fin (r + 1) => q') (fun _ => hMapDivIdentity_2) (fun _ => by linarith) hAddNonneg_2 logHeightLeNum
    (fun P => SysMeasurableSumTheory.eqvCore sc.n ϖ r 0 g hfnImpl P) hsh
  have hcP : hCommIdentity ≤ c := by omega
  have hLogEqBy_331 : ⌈(affineHeightIdeal : ℝ) * Real.log Θ / g.η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hOneStrictBound_2)) g.hValuePos_2.le
    push_cast
    linarith
  have M1Impl := TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω (Finset.range (r + 1)) (fun _ => Θ ^ (-((2 * A + 10 : ℕ) : ℝ)))
    (fun k P => DistSubmoduleCondition (Θ ^ (-((2 * A + 10 : ℕ) : ℝ)))
      (coreInProof_17 (w := w) sc.n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k (IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f))) P) (coreInProof sc.n ϖ r 0 g f P))
    (fun k hk => hConeSys w sc g (ParWidthFactorialBoundTestData.mono (by omega) invLeInv) (SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hStepIdentity_2 coefficientNormInProof hcP)
      ((pow_le_pow_right₀ hBaseIdentity_4 hcP).trans hExpLeMul_5) hByIdentity ((pow_le_pow_right₀ hG1Impl hcP).trans hPowEqPowLePowRight) he Θ r k hr1
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hrn realInProof_61 hΘ ((pow_le_pow_right₀ hOneStrictBound_2 hcP).trans hPowBound_3) logInProof_151 hNeZeroIffExists_11 hη
      ϖ i₀ hLogEqBy_331 hLeTransIdentity_34 hϖ f hfnImpl hf)
  set a : ℝ := Θ ^ A with mvPowerSeriesSlice
  have ha : 1 ≤ a := one_le_pow₀ hOneStrictBound_2
  have hLeMaxLeftIdentity : Θ ^ (2 * A + 10) = a ^ 2 * Θ ^ 10 := by rw [mvPowerSeriesSlice]; ring
  have hA' : Θ ^ (-((2 * A + 10 : ℕ) : ℝ)) = (a ^ 2 * Θ ^ 10)⁻¹ := by
    rw [Real.rpow_neg hFrameIdentity_4.le, Real.rpow_natCast, hLeMaxLeftIdentity]
  have hA : Θ ^ (-(A : ℝ)) = a⁻¹ := by rw [Real.rpow_neg hFrameIdentity_4.le, Real.rpow_natCast]
  have hv0Impl : 0 ≤ (a ^ 2 * Θ ^ 10)⁻¹ := by positivity
  have hErrBound : ∀ j ≤ 6, ResidueFamilyEstimates.oneInProof sc j ≤ (a ^ 2 * Θ ^ 10)⁻¹ := by
    intro j hj
    have h1 := ArrowCongrApplyProdCongrApplyTheory.powBoundInProof_855 coefficientNormInProof hj
    have h2 : Θ ^ (2 * A + 10) ≤ sc.T ^ (1 / 729 : ℝ) := by
      have h := oneLeExpExp (2 * A + 10) 729 (by norm_num) (by omega)
      norm_num at h ⊢
      exact h
    unfold ResidueFamilyEstimates.oneInProof
    refine h1.trans ?_
    rw [Real.rpow_neg hT0Impl.le, ← hLeMaxLeftIdentity]
    exact inv_anti₀ (by positivity) h2
  have h5 := hErrBound 5 (by norm_num)
  have h6Impl := hErrBound 6 le_rfl
  have hLamEqZeroLe : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg hT0Impl.le _
  have relIndexInProof_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := Real.rpow_nonneg hT0Impl.le _
  have hPowEqBy_401 : 62 * (a ^ 2 * Θ ^ 10)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have h2 : Θ ^ 10 ≤ a ^ 2 * Θ ^ 10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha)
    norm_num at h1
    linarith
  rw [hA]
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω M1Impl M2) ?_ fun P hP hQ E hE => ?_
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hA']
    have := ArrowCongrApplyProdCongrApplyTheory.powBoundInProof_318 hΘ ha realInProof_61 relIndexInProof_2 h6Impl
    push_cast
    linarith
  · obtain ⟨h7, asIdealInProof_4, hPowEqBy_24, hPY⟩ := hMemFilterIdentity_7 P hP
    have hAddBound_23 := ArrowCongrApplyProdCongrApplyTheory.isSaturated_8 w.fueterPolyaConjectureStatement g f hfnImpl hf P (by linarith) hPowEqBy_24
    have hValueNonneg : 0 ≤ (a ^ 2 * Θ ^ 10)⁻¹ + (20 * ResidueFamilyEstimates.oneInProof sc 6 + 4 * (10 * ResidueFamilyEstimates.oneInProof sc 5) + ResidueFamilyEstimates.oneInProof sc 6) := by
      linarith
    have hPowBound_153 : (a ^ 2 * Θ ^ 10)⁻¹ + (20 * ResidueFamilyEstimates.oneInProof sc 6 + 4 * (10 * ResidueFamilyEstimates.oneInProof sc 5) + ResidueFamilyEstimates.oneInProof sc 6) ≤
        62 * (a ^ 2 * Θ ^ 10)⁻¹ := by linarith
    have hd := ArrowCongrApplyProdCongrApplyTheory.isSaturatedPolynomial_3 (w := w) hr1 sc.nBound hValueNeZero_16 g f P h7 asIdealInProof_4 hAddBound_23 hValueNonneg (by linarith)
      (fun k hk => by
        intro E₁ E₂ h
        refine (hQ.1 k (Finset.mem_range.2 (by omega)) E₁ E₂ h).trans ?_
        rw [hA']
        linarith)
      (fun E hE => (hQ.2 E hE).trans (by linarith)) hE
    refine hd.trans ?_
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have hL : ((r : ℝ) + 1) * sc.n * Real.log (P : ℕ) ≤ ((r : ℝ) + 1) * Θ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hPY) (Nat.cast_nonneg _)) logInProof_151
    exact ArrowCongrApplyProdCongrApplyTheory.addBound_325 hΘ ha (Nat.cast_nonneg r) realInProof_61 hL hValueNonneg hPowBound_153

end ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory
