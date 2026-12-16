module

public import P.EntropyEstimates.ShiftedEntropyInequality.ScInvAnti
public import P.EntropyEstimates.ShiftedEntropyInequality.SqrtPolynomial
public import P.EntropyEstimates.ShiftedEntropyInequality.NeZeroLeSc2
public import P.EntropyEstimates.ShiftedEntropyInequality.ExistsNeZeroMatrix
public import P.EntropyEstimates.ShiftedEntropyInequality.MatrixBound2
public import P.EntropyEstimates.ShiftedEntropyInequality.NeZeroLeSc4
public import P.EntropyEstimates.ShiftedEntropyInequality.IcoIndicator2
public import P.EntropyEstimates.ShiftedEntropyInequality.PowBound
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RLeScTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem addLeMatrix_10 {Y X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [MetricSpace Y] [RadialMetricAction Y]
    [IsCompleteCAT0 Y] (ι : Y → X) (hι : ∀ u v, conePairing (ι u) (ι v) = conePairing u v) {a b : X} {x g : Y} {ϖ : ℝ≥0}
    (hϖ : 0 < (ϖ : ℝ)) {L δ M : ℝ} (hL : L * ϖ ≤ conePairing x g) (ha : dist a (ι (ϖ⁻¹ • x)) ≤ δ)
    (hb : dist b (ι g) ≤ δ) (hna : radius a ≤ M) (hnb : radius b ≤ M) :
    L - (δ * M + (M + δ) * δ) ≤ conePairing a b := by
  have i1Impl := matrixLeDist_2 a b (ι g)
  have i2Impl := matrixLeDist_2 (ι g) a (ι (ϖ⁻¹ • x))
  rw [matrixIdentity (ι g) a, matrixIdentity (ι g) (ι (ϖ⁻¹ • x)), hι, matrixIdentity_4] at i2Impl
  have hng : radius (ι g) ≤ M + δ := by
    have h1 : radius (ι g) ≤ dist (ι g) b + radius b := by
      show dist (ι g) 0 ≤ dist (ι g) b + dist b 0
      exact dist_triangle _ _ _
    rw [dist_comm] at h1
    linarith
  have hNegNeZeroDistinct_3 : 0 ≤ radius a := dist_nonneg
  have hDistNonnegIdentity_2 : 0 ≤ radius (ι g) := dist_nonneg
  have hd1Impl : 0 ≤ dist b (ι g) := dist_nonneg
  have hd2Impl : 0 ≤ dist a (ι (ϖ⁻¹ • x)) := dist_nonneg
  have hPowBound_122 : L ≤ ((ϖ⁻¹ : ℝ≥0) : ℝ) * conePairing x g := by
    rw [NNReal.coe_inv, le_inv_mul_iff₀ hϖ]
    linarith [mul_comm L (ϖ : ℝ)]
  have e1 : radius a * dist b (ι g) ≤ M * δ := mul_le_mul hna hb hd1Impl (hNegNeZeroDistinct_3.trans hna)
  have e2 : radius (ι g) * dist a (ι (ϖ⁻¹ • x)) ≤ (M + δ) * δ := mul_le_mul hng ha hd2Impl (hDistNonnegIdentity_2.trans hng)
  have a1 := (abs_le.mp i1Impl).1
  have a2 := (abs_le.mp i2Impl).1
  linarith

theorem neZeroLeSc_6 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : UltrafilterTendstoAtTopRepData, padicAlgCl c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.AtTopMeasureCondition sc' (Q' i) (Cone.coneInProof_2 sc'.n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q' α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q', IsUniformLocal B →
      sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
        5 * κ * (subringInProof_13 m : ℝ) * (gam - ε / 2) - 1 / 2 ≤ conePairing (w.A.reduceFiltration P ((famInProof_10 (κ := κ) ϖ R' K).Y B)) (w.A.reduceFiltration P ((FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B)) := by
  obtain ⟨MatrixConditionCondition, caImpl, ha⟩ := neZeroLeSc hH
  obtain ⟨cjImpl, hj⟩ := IndicatorConeTheory.existsNeZeroMatrix_17
  obtain ⟨CsImpl, cs, hs⟩ := IndicatorConeTheory.neZeroLeSc_2 hH
  obtain ⟨ce, he⟩ := powBoundInProof_253 (MatrixConditionCondition + 1) (MatrixConditionCondition + 1)
  refine ⟨MatrixConditionCondition + CsImpl, caImpl + cjImpl + cs + ce + 10, ?_⟩
  intro w sc g hE ε Θ r κ m N inlInr ϖ i₀ kl hMap hS R' hPowEqLeCeil hHRIdentity sc' hEImpl hω hT hG hn Q' hPolynomialIdentity_5 dirInProof_10 inlInrSc K J' B hB
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLe_50 : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowIdentity_163 : ∀ c', c' ≤ caImpl + cjImpl + cs + ce + 10 → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ hOneStrictBound_2 h).trans hS.hPowBound_7
  have logInProof_149 : sc.T ^ (caImpl + cjImpl + cs + ce + 10) ≤ g.β := hE.logBound.2.2.2.1
  have hLeTransIdentity_39 : (100 : ℝ) ≤ g.β := le_trans hTBound_2 (le_trans (le_self_pow₀ coefficientNormInProof (by omega)) logInProof_149)
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hlo : (g.β * sc.T) ^ (caImpl + cjImpl + cs + ce + 10) ≤ sc.lo := hE.logBound.2.2.2.2.1
  have hfaImpl : UnivFilterCondition_2 ((g.β * sc.T) ^ caImpl) Q' := dirInProof_10.mono (pow_le_pow_right₀ hBaseIdentity_4 (by omega))
  have hfsImpl : UnivFilterCondition_2 ((g.β * sc.T) ^ cs) Q' := dirInProof_10.mono (pow_le_pow_right₀ hBaseIdentity_4 (by omega))
  obtain ⟨-, -, hnx, hny⟩ := ha w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega))
    R' hPowEqLeCeil hHRIdentity sc' (hEImpl.mono (by omega)) hω hT hG hn Q' hfaImpl inlInrSc K J' B hB
  have hmn : m ≤ sc.n := hS.hMLeR.trans hS.r_le_n
  have hMBound_6 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.hMLeR).trans hS.r_le
  have hj' := hj w sc g (hE.mono (by omega)) Θ hLe_50 (hPowIdentity_163 cjImpl (by omega)) κ m hMBound_6 hS.realInProof_6 Q'
    (IndicatorConeTheory.icoIndicator_5 g m i₀ kl hMap) J' B hB
  have hs' := hs w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega))
    R' hPowEqLeCeil hHRIdentity sc' (hEImpl.mono (by omega)) hω hT hG hn Q' hfsImpl inlInrSc K B hB
  have hScInProof_15 := he sc Θ hLe_50 (hPowIdentity_163 ce (by omega))
  have hScInProof_14 : ResidueFamilyEstimates.oneInProof sc 4 ≤ ResidueFamilyEstimates.oneInProof sc 5 := analyticAtBound sc 4
  have hUnfoldIdentity_12 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 4 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hOneBoundIdentity_9 : ResidueFamilyEstimates.oneInProof sc 4 ≤ 1 := oneBound_59 sc 4
  have hkeyImpl : ResidueFamilyEstimates.oneInProof sc 4 * Θ ^ MatrixConditionCondition + (Θ ^ MatrixConditionCondition + ResidueFamilyEstimates.oneInProof sc 4) * ResidueFamilyEstimates.oneInProof sc 4 ≤ 1 / 2 := by
    have hpowImpl : Θ ^ (MatrixConditionCondition + 1) = Θ ^ MatrixConditionCondition * Θ := pow_succ Θ MatrixConditionCondition
    have hC0Impl : 0 ≤ Θ ^ MatrixConditionCondition := by positivity
    have hcomapImpl : 1 ≤ Θ ^ MatrixConditionCondition := one_le_pow₀ hOneStrictBound_2
    have h5 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := hUnfoldIdentity_12.trans hScInProof_14
    have h6Impl : ResidueFamilyEstimates.oneInProof sc 5 * (Θ ^ MatrixConditionCondition * Θ) ≤ 1 / 3 := by
      have h := hScInProof_15
      rw [hpowImpl] at h
      have e : ResidueFamilyEstimates.oneInProof sc 5 * (1 + Θ ^ MatrixConditionCondition * Θ + 2 * (Θ ^ MatrixConditionCondition * Θ)) =
          ResidueFamilyEstimates.oneInProof sc 5 + 3 * (ResidueFamilyEstimates.oneInProof sc 5 * (Θ ^ MatrixConditionCondition * Θ)) := by ring
      rw [e] at h
      linarith
    have h7 : ResidueFamilyEstimates.oneInProof sc 5 * Θ ^ MatrixConditionCondition ≤ 1 / 300 := by
      have h1 : ResidueFamilyEstimates.oneInProof sc 5 * Θ ^ MatrixConditionCondition * 100 ≤ ResidueFamilyEstimates.oneInProof sc 5 * Θ ^ MatrixConditionCondition * Θ :=
        mul_le_mul_of_nonneg_left hLe_50 (by positivity)
      have e2 : ResidueFamilyEstimates.oneInProof sc 5 * (Θ ^ MatrixConditionCondition * Θ) = ResidueFamilyEstimates.oneInProof sc 5 * Θ ^ MatrixConditionCondition * Θ := by ring
      linarith
    have h8Impl : ResidueFamilyEstimates.oneInProof sc 5 ≤ 1 / 300 := by
      have := le_mul_of_one_le_right h5 hcomapImpl
      linarith
    have h9Impl : ResidueFamilyEstimates.oneInProof sc 4 * Θ ^ MatrixConditionCondition ≤ 1 / 300 := le_trans (mul_le_mul_of_nonneg_right hScInProof_14 hC0Impl) h7
    have h10Impl : ResidueFamilyEstimates.oneInProof sc 4 ≤ 1 / 300 := hScInProof_14.trans h8Impl
    have h11Impl : ResidueFamilyEstimates.oneInProof sc 4 * ResidueFamilyEstimates.oneInProof sc 4 ≤ ResidueFamilyEstimates.oneInProof sc 4 * 1 := mul_le_mul_of_nonneg_left hOneBoundIdentity_9 hUnfoldIdentity_12
    have e3Impl : ResidueFamilyEstimates.oneInProof sc 4 * Θ ^ MatrixConditionCondition + (Θ ^ MatrixConditionCondition + ResidueFamilyEstimates.oneInProof sc 4) * ResidueFamilyEstimates.oneInProof sc 4 =
        2 * (ResidueFamilyEstimates.oneInProof sc 4 * Θ ^ MatrixConditionCondition) + ResidueFamilyEstimates.oneInProof sc 4 * ResidueFamilyEstimates.oneInProof sc 4 := by ring
    linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hτ1 : sc.τ ≤ 1 := by
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT0Impl]
      linarith [sc.addLeLog, (div_le_one hT0Impl).mpr coefficientNormInProof, show 1 / sc.T ≤ 1 from (div_le_one hT0Impl).mpr coefficientNormInProof]
    exact sc.hPowBound_2.trans (pow_le_one₀ (div_nonneg sc.valuePos.le hT0Impl.le) he)
  have hPowBound_3 : Θ ≤ sc.T := by simpa using hPowIdentity_163 1 (by omega)
  have hMulEqMulLeMulOfNonnegRight_24 : 100 * sc.T ≤ g.β * sc.T := mul_le_mul_of_nonneg_right hLeTransIdentity_39 hT0Impl.le
  have hMulEqLeMulOfOneLeRight_9 : 100 ≤ g.β * sc.T := by linarith
  have hMulEqLeMulOfOneLeLeft_2 : sc.T ≤ g.β * sc.T := by linarith
  have hMulEqLeSelfPow : g.β * sc.T < sc.lo := by
    have h1 : g.β * sc.T < (g.β * sc.T) ^ 2 := by
      have h1Impl : 1 < g.β * sc.T := by linarith
      calc g.β * sc.T = g.β * sc.T * 1 := (mul_one _).symm
        _ < g.β * sc.T * (g.β * sc.T) := mul_lt_mul_of_pos_left h1Impl (by linarith)
        _ = (g.β * sc.T) ^ 2 := (sq _).symm
    have h2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (caImpl + cjImpl + cs + ce + 10) := pow_le_pow_right₀ hBaseIdentity_4 (by omega)
    linarith
  have hValueNonneg_21 := g.hValuePos_2
  have hε0 := hS.ε_pos
  have hb0Impl := g.hValuePos
  have hExpEqExpPos : 0 < Real.exp (i₀ * g.η) := Real.exp_pos _
  have hWithZeroIdentity : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hValueNeZero_16 : (0 : ℝ) < ϖ := by rw [hS.hExpIdentity]; positivity
  have hMulEqExp_2 : ((5 * ϖ : ℝ≥0) : ℝ) = 2 * (g.β * Real.exp (i₀ * g.η)) := by push_cast; rw [hS.hExpIdentity]; ring
  have hlev : (1 : ℝ≥0) ≤ 5 * ϖ := by
    have : (1 : ℝ) ≤ ((5 * ϖ : ℝ≥0) : ℝ) := by
      rw [hMulEqExp_2]
      have := le_mul_of_one_le_right hb0Impl.le hWithZeroIdentity
      linarith
    exact_mod_cast this
  have hLogIdentity_7 : 2 ≤ Real.exp (hMap * g.η) := by
    have h1 : Real.log 2 / g.η ≤ hMap := by rw [hS.hLogIdentity]; exact Nat.le_ceil _
    have h2 : Real.log 2 ≤ hMap * g.η := by rwa [div_le_iff₀ hValueNonneg_21] at h1
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h2
  have existsDenCast : Real.exp (-(kl * g.η)) ≤ ε := by
    have h1 : Real.log ε⁻¹ / g.η ≤ kl := by rw [hS.finCasesEq]; exact Nat.le_ceil _
    have h2 : Real.log ε⁻¹ ≤ kl * g.η := by rwa [div_le_iff₀ hValueNonneg_21] at h1
    rw [Real.log_inv] at h2
    calc Real.exp (-(kl * g.η)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε0
  have hExpIdentity_83 : Real.exp (((i₀ + hMap : ℕ) : ℝ) * g.η) = Real.exp (i₀ * g.η) * Real.exp (hMap * g.η) := by
    rw [← Real.exp_add]; push_cast; ring_nf
  have hExpIdentity_89 : Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) = Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)) := by
    rw [← Real.exp_add, Nat.cast_sub hS.nBound_2]; ring_nf
  have hupImpl : ((5 * ϖ : ℝ≥0) : ℝ) ≤ g.β * Real.exp (((i₀ + hMap : ℕ) : ℝ) * g.η) := by
    rw [hMulEqExp_2, hExpIdentity_83]
    have h := mul_le_mul_of_nonneg_left hLogIdentity_7 (by positivity : (0 : ℝ) ≤ g.β * Real.exp (i₀ * g.η))
    calc 2 * (g.β * Real.exp (i₀ * g.η)) = g.β * Real.exp (i₀ * g.η) * 2 := by ring
      _ ≤ g.β * Real.exp (i₀ * g.η) * Real.exp (hMap * g.η) := h
      _ = g.β * (Real.exp (i₀ * g.η) * Real.exp (hMap * g.η)) := by ring
  have hdownImpl : g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) ≤ ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ) := by
    rw [hMulEqExp_2, hExpIdentity_89]
    have h := mul_le_mul_of_nonneg_left existsDenCast (by positivity : (0 : ℝ) ≤ g.β * Real.exp (i₀ * g.η))
    calc g.β * (Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)))
        = g.β * Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)) := by ring
      _ ≤ g.β * Real.exp (i₀ * g.η) * ε := h
      _ = ε / 2 * (2 * (g.β * Real.exp (i₀ * g.η))) := by ring
  have hsub : Set.Ioc (ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ)) ((5 * ϖ : ℝ≥0) : ℝ) ⊆ iocExp g i₀ kl hMap := by
    rintro μ ⟨h1, h2⟩
    exact ⟨lt_of_le_of_lt hdownImpl h1, h2.trans hupImpl⟩
  have hAddBound_23 : g.β * Real.exp (((i₀ + hMap : ℕ) : ℝ) * g.η) ≤ g.β * sc.T := by
    have hK : ((i₀ + hMap : ℕ) : ℝ) * g.η ≤ g.K * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS.hAddBound_4) hValueNonneg_21.le
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hK).trans hE.logBound.2.2.1) hb0Impl.le
  have hExpEqBy_102 : 1 < g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) := by
    have h := Real.one_le_exp (by positivity : (0 : ℝ) ≤ ((i₀ - kl : ℕ) : ℝ) * g.η)
    have := le_mul_of_one_le_right hb0Impl.le h
    linarith
  have hmeas : MeasurableSet (iocExp g i₀ kl hMap) := by unfold iocExp; exact measurableSet_Ioc
  have hhi : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc (((5 * ϖ : ℝ≥0) : ℝ) / 2) ((5 * ϖ : ℝ≥0) : ℝ) →
      (i : ℕ) + j < m → 1 ≤ IndicatorConeTheory.icoIndicator_5 g m i₀ kl hMap i j μ := by
    rintro i j μ ⟨h1, h2⟩ hij
    refine IndicatorConeTheory.oneLeIcoIndicator g ⟨?_, h2.trans hupImpl⟩ hij
    rw [hMulEqExp_2] at h1
    linarith
  have hScIdentity_5 : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ),
      μ ∈ Set.Ioc (ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ)) (((5 * ϖ : ℝ≥0) : ℝ) / 2) →
      j < m → 1 ≤ IndicatorConeTheory.icoIndicator_5 g m i₀ kl hMap i j μ := by
    rintro i j μ ⟨h1, h2⟩ hj
    refine IndicatorConeTheory.oneLeIcoIndicator_2 g ⟨lt_of_le_of_lt hdownImpl h1, ?_⟩ hj
    rw [hMulEqExp_2] at h2
    linarith
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hs' hj') (by norm_num) ?_
  rintro P hP ⟨hPs, hPj⟩
  have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
  obtain ⟨hScInProof, hPY⟩ := sc.existsComputableEffectiveCase P hP
  have hPropDecidable : sc.lo ≤ ((P : ℕ) : ℝ) := by exact_mod_cast hScInProof
  have hMStrictBound_2 : m < (P : ℕ) := by
    have : (m : ℝ) < ((P : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hPStrictBound : 20 / (ε / 2) < ((P : ℕ) : ℝ) := by
    have e : 20 / (ε / 2) = 40 * ε⁻¹ := by field_simp; ring
    rw [e]
    have := hS.hLe_36
    linarith
  have hIooIdentity : iocExp g i₀ kl hMap ⊆ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ) := by
    rw [w.fueterPolyaConjectureStatement.1 (P : ℕ)]
    rintro μ ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hQPos : ∀ α : matrixInProof_2 κ m, (0 : ℝ) < Q' α.2 := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQP : ∀ α : matrixInProof_2 κ m, (((P : ℕ) : ℝ) ^ sc.n) ≤ sc.τ / 10 * Q' α.2 := by
    intro α
    have hh := (J' α).hat
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
    linarith
  obtain ⟨E, squarefreeInProof_10, hOneLeMul_5⟩ := zModLePow_2 (q := fun α : matrixInProof_2 κ m => Q' α.2)
    (X := fun α o => B o α) hB (m := (P : ℕ) ^ sc.n) (fun α => by
      have h1 := hQP α
      have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ Q' α.2 :=
        calc ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ / 10 * Q' α.2 := h1
          _ ≤ 1 * Q' α.2 := mul_le_mul_of_nonneg_right (by linarith [hτ1, sc.valuePos_2]) (hQPos α).le
          _ = Q' α.2 := one_mul _
      exact_mod_cast h2)
  have idealSpan_49 : SubmoduleCondition_2 sc.τ E (fun α o => ((B o α).val : ℤ)) := by
    refine ⟨squarefreeInProof_10, fun α => (hOneLeMul_5 α).trans ?_⟩
    rw [div_le_iff₀ (hQPos α)]
    push_cast
    have h1 := hQP α
    have h2 := mul_nonneg sc.valuePos_2.le (hQPos α).le
    linarith
  have hZu : IsUniformLocal (fun o (k : Fin κ) (i : Fin (m + 1)) => E (k, i) o) :=
    ExportDependsOnTheory.submoduleIndep idealSpan_49.1 (Equiv.curry (Fin κ) (Fin (m + 1)) (ZMod ((P : ℕ) ^ sc.n)))
  have hxs := hPs h7 (fun o k i => E (k, i) o) idealSpan_49
  have hxj := hPj h7 (fun o k i => E (k, i) o) idealSpan_49
  obtain ⟨hfix, hx'⟩ := IndicatorConeTheory.matrixBound_40 (w.sys P h7) w.fueterPolyaConjectureStatement h7 hMStrictBound_2 sc.nBound hmn hZu hlev hmeas hIooIdentity
  have hSysIdentity_2 := subringLeMatrix (w.sys P h7) w.fueterPolyaConjectureStatement h7 hMStrictBound_2 sc.nBound hmn hZu (ε := ε / 2) (by linarith)
    (by linarith [hS.cardDepLe]) hPStrictBound hlev hmeas hsub hIooIdentity (IndicatorConeTheory.icoIndicator_6 g hmn i₀ kl hMap)
    (IndicatorConeTheory.icoIndicatorIdentity_2 g m i₀ kl hMap) hhi hScIdentity_5 hfix hx'
  have hna : radius (w.A.reduceFiltration P ((famInProof_10 (κ := κ) ϖ R' K).Y B)) ≤ Θ ^ MatrixConditionCondition := by rw [ArithmeticGaussianGeometry.resIdentity_3]; exact hnx
  have hnb : radius (w.A.reduceFiltration P ((FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B)) ≤ Θ ^ MatrixConditionCondition := by
    rw [ArithmeticGaussianGeometry.resIdentity_3]; exact hny
  have hfin := addLeMatrix_10 (w.core P).evalEqZero_2 (fun u v => ((w.core P).isometryDistEqEq_2 u v).1) hValueNeZero_16
    (L := 5 * κ * (subringInProof_13 m : ℝ) * (gam - ε / 2)) (by
      refine le_of_eq_of_le ?_ hSysIdentity_2
      push_cast
      ring) hxs hxj hna hnb
  calc 5 * κ * (subringInProof_13 m : ℝ) * (gam - ε / 2) - 1 / 2
      ≤ 5 * κ * (subringInProof_13 m : ℝ) * (gam - ε / 2) -
          (ResidueFamilyEstimates.oneInProof sc 4 * Θ ^ MatrixConditionCondition + (Θ ^ MatrixConditionCondition + ResidueFamilyEstimates.oneInProof sc 4) * ResidueFamilyEstimates.oneInProof sc 4) := by linarith [hkeyImpl]
    _ ≤ _ := hfin

end ArtinLSeries.Filter.RLeScTheory
