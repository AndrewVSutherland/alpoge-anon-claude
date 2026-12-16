module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroMatrix2
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard2
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroLog
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxProfiles.RampProfileBounds.CoeffCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.RCeilPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

private theorem powBoundInProof_364 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {M t : ℝ} (hMNonneg : 0 ≤ M)
    (hM : M ≤ sc.T ^ (1 / 1000 : ℝ) + 3) (ht : sc.T ≤ t) :
    ResidueFamilyEstimates.oneInProof sc 1 + 100 * (M / sc.T) + 100 / t ≤ o₁ sc := by
  have hT0Impl : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hT0Impl
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT0Impl
  set s := sc.T ^ ((1 / 3 : ℝ) ^ 5) with hs
  have hSqrtPosIdentity : 0 < s := Real.rpow_pos_of_pos hLtOfLtOfLeIdentity _
  have hScIdentity_17 : sc.T = s ^ (243 : ℕ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]; norm_num
  have hLogEqBy_7 : ResidueFamilyEstimates.oneInProof sc 1 = s⁻¹ ^ (81 : ℕ) := by
    rw [inv_pow, hs, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le, ← Real.rpow_neg hLtOfLtOfLeIdentity.le, ResidueFamilyEstimates.oneInProof]; norm_num
  have ho : o₁ sc = s⁻¹ := by
    rw [o₁, ResidueFamilyEstimates.oneInProof, Real.rpow_neg hLtOfLtOfLeIdentity.le]
  have hValueNeZero_23 : 10 ≤ s := by
    by_contra hlt
    push Not at hlt
    have h1 : s ^ 243 < (10 : ℝ) ^ 243 := pow_lt_pow_left₀ hlt hSqrtPosIdentity.le (by norm_num)
    have h2 : (10 : ℝ) ^ 243 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : sc.T < 10 ^ 5000 := by rw [hScIdentity_17]; exact h1.trans_le h2
    exact absurd hT0Impl (not_le.mpr h3)
  have hMs : M ≤ 2 * s := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ s := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    linarith
  set u := s⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr hSqrtPosIdentity
  have hu1 : u ≤ 1 / 10 := by
    rw [hu, one_div]; exact inv_anti₀ (by norm_num) hValueNeZero_23
  have hsuImpl : s * u = 1 := mul_inv_cancel₀ hSqrtPosIdentity.ne'
  have hTuImpl : sc.T⁻¹ = u ^ 243 := by rw [hScIdentity_17, hu, inv_pow]
  have hLogLePow_14 : M / sc.T ≤ 2 * u ^ 242 := by
    rw [div_eq_mul_inv, hTuImpl]
    calc M * u ^ 243 ≤ (2 * s) * u ^ 243 := by gcongr
      _ = 2 * ((s * u) * u ^ 242) := by ring
      _ = 2 * u ^ 242 := by rw [hsuImpl, one_mul]
  have htT : 100 / t ≤ 100 * u ^ 243 := by
    rw [← hTuImpl, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) hLtOfLtOfLeIdentity ht
  have hu2 : u ^ 2 ≤ 1 / 100 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 / 1000 := by nlinarith
  have a1 : u ^ 80 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have a2 : u ^ 241 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have a3 : u ^ 242 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have e1 : u ^ 81 = u * u ^ 80 := by ring
  have e2 : u ^ 242 = u * u ^ 241 := by ring
  have e3Impl : u ^ 243 = u * u ^ 242 := by ring
  have b1Impl : u * u ^ 80 ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (a1.trans hu2) hu0.le
  have b2Impl : u * u ^ 241 ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (a2.trans hu3) hu0.le
  have b3Impl : u * u ^ 242 ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (a3.trans hu3) hu0.le
  rw [hLogEqBy_7, ho]
  nlinarith

theorem existsNeZeroMatrix_20 (hS : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    padicAlgCl c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → AlgNumberFieldDegPadicValNatData a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.matrixInProof_10 a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.matrixInProof_10 a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.matrixInProof_10 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (ofApply h η (matrixInProof_118 A f) α)), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_148 e h η lam A f))
        (e.famBox_7 hH.inj wi t R'' hH.completionIdentityGt (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) lo
        (U - Real.log Hn - 20 * Real.log sc.T) (Θ * Real.sqrt η + 3 * o₁ sc) := by
  obtain ⟨c₀, hlowImpl⟩ := existsNeZeroMatrix_6
  refine ⟨c₀ + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl rInProof_4 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE tendstoFilter_6 hMBound_6 hSup
    hEvalGtElim hR1 hR2Impl hq cardInProof_128 hlo hLogLeU hRangeFilterMembership mvPolynomialInProof_1059 hAddLeFoldl hUT ζ hζ
  have hE0 : padicAlgCl c₀ Θ sc h η (Fintype.card σ) := padicAlgCl.mono (Nat.le_succ c₀) hE
  have hByIdentity : ResidueFamilyEstimates.TendstoNhdsCondition sc := hE.subfieldIdentity_2
  have hT0Impl : (10 : ℝ) ^ 5000 ≤ sc.T := hByIdentity.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hT0Impl
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT0Impl
  have hExpBound_10 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT0Impl
  clear hT0Impl
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have ht0Impl : sc.T ^ c₀ ≤ (t : ℝ) := (pow_le_pow_right₀ coefficientNormInProof (Nat.le_succ c₀)).trans tendstoFilter_6
  have htT : sc.T ≤ (t : ℝ) := by
    have := pow_le_pow_right₀ coefficientNormInProof (Nat.succ_le_succ (Nat.zero_le c₀))
    rw [pow_one] at this
    exact this.trans tendstoFilter_6
  have htposImpl : (0 : ℝ) < t := lt_of_lt_of_le hLtOfLtOfLeIdentity htT
  have hz : ∀ α, Real.log (q α) ≤ z := fun α => (hq α).2.2.1
  have hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hE.hCardLePow
  have hG : sc.T ≤ sc.G := sc.maxBound
  have hrange : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (R'' : ℝ) / t := by
    have hLogLePow_14 : (Fintype.card σ : ℝ) ≤ sc.G := by
      refine hM.trans (le_trans ?_ hG)
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = sc.T := Real.rpow_one _
    have hPowEqLeTrans_13 : 10 ≤ sc.G := le_trans hExpBound_10 hG
    have hG3 : (10 : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) hPowEqLeTrans_13 3
    have h5 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ sc.G ^ 5 := by
      have hG0Impl : (0 : ℝ) ≤ sc.G := le_trans (by norm_num) hPowEqLeTrans_13
      have hGLeMul : sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left hLogLePow_14 hG0Impl
      have liftInProof_38 : (10 : ℝ) * 10 ≤ sc.G * sc.G := mul_le_mul hPowEqLeTrans_13 hPowEqLeTrans_13 (by norm_num) hG0Impl
      have hMBound_13 : Real.sqrt (Fintype.card σ) ≤ sc.G :=
        Real.sqrt_le_iff.mpr ⟨hG0Impl, by nlinarith⟩
      have hLogLeS_2 : Real.log sc.T ≤ sc.G := by
        have := Real.log_le_sub_one_of_pos hLtOfLtOfLeIdentity
        linarith
      have relIndexInProof_2 : 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ 60 * (sc.G * sc.G) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hMBound_13 hLogLeS_2 hLogBound_37 hG0Impl) (by norm_num)
      have mvPolynomialInProof_45 : (sc.G * sc.G) * 10 ^ 3 ≤ (sc.G * sc.G) * sc.G ^ 3 :=
        mul_le_mul_of_nonneg_left hG3 (mul_nonneg hG0Impl hG0Impl)
      have : sc.G ^ 5 = (sc.G * sc.G) * sc.G ^ 3 := by ring
      linarith only [hGLeMul, liftInProof_38, relIndexInProof_2, mvPolynomialInProof_45, this]
    refine h5.trans ?_
    rw [le_div_iff₀ htposImpl]
    nlinarith
  have hlab : ∀ v, CoeffCondition_3 (e.famBox_2 (ν v) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) ((R'' : ℝ) / t)
      (((Fintype.card σ : ℝ) + 3) / sc.T) := fun v =>
    ArtinLSeries.CutOutInWeightImpl.MeasureTheoryMonoTheory.coeffCondition_4 (coeffConditionGtCard_2 e ζ hζ (ν v) hByIdentity hM) hrange
  have hAlgebraMapIffValuation : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_118 A f)) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) lo U (ResidueFamilyEstimates.oneInProof sc 1) := by
    intro Q _ hQq hPosOfNeZeroIdentity matrixMorGt
    have key : ∀ α, Le (ResidueFamilyEstimates.zMod_29 (Q α) (q α)) (matrixMorGt α).toNeZeroSubmoduleZModDigitsData.toFamImpl (ζ α).toFamImpl (ResidueFamilyEstimates.oneInProof sc 1) := by
      intro α
      have hc0 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr hLtOfLtOfLeIdentity
      have hAevalGtElim : Q α ≠ 0 := NeZero.ne _
      have : NeZero (Q α * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero hAevalGtElim (pow_ne_zero _ hc0.ne')⟩
      have hPowEqOneLePow_20 : (1 : ℝ) ≤ ⌈sc.T⌉₊ := by exact_mod_cast hc0
      have hPowEqBy_230 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
        have := Nat.ceil_lt_add_one hLtOfLtOfLeIdentity.le
        linarith
      have hQPos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero hAevalGtElim
      have hLogIdentity_22 : Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) = Real.log (Q α) + 10 * Real.log ⌈sc.T⌉₊ := by
        push_cast
        rw [Real.log_mul hQPos.ne' (by positivity), Real.log_pow]
        norm_num
      have hLogEqLogNonneg_21 : 0 ≤ Real.log (⌈sc.T⌉₊ : ℝ) := Real.log_nonneg hPowEqOneLePow_20
      have hLogCard : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
        rw [← Real.log_mul (by norm_num) hLtOfLtOfLeIdentity.ne']
        exact Real.log_le_log (by linarith) hPowEqBy_230
      have hLogIdentity_3 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
      have hRInProof_7 := hPosOfNeZeroIdentity α
      have hLogEqBy_126 : Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ U + 30 * Real.log sc.T := by
        rw [hLogIdentity_22]; nlinarith
      have hLogEqLogLeLog_3 : lo ≤ Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
        rw [hLogIdentity_22]; nlinarith
      have hEqInProof_41 := ((hSup (matrixInProof_118 A f α) (hH.ok α)).1 (Q α * ⌈sc.T⌉₊ ^ 10) hLogEqLogLeLog_3 hLogEqBy_126).some
      have hLeTransIdentity_75 : (Q α : ℝ) * sc.T ^ 10 ≤ ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLtOfLtOfLeIdentity.le (Nat.le_ceil _) 10) hQPos.le
      exact ResidueFamilyEstimates.zMod_52 (fun _ _ => le_rfl) (matrixMorGt α) (matrixMorGt α) hLeTransIdentity_75 (hLogEqBy_126.trans hUT) hEqInProof_41 (hζ α) (hQq α)
        (by linarith [hRInProof_7.2]) hByIdentity
    have hpi := ArtinLSeries.FamilyOperations.actGt_2 key
    have hsq : Real.sqrt (∑ _α : σ, ResidueFamilyEstimates.oneInProof sc 1 ^ 2) = ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card σ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (show (0 : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 1 from Real.rpow_nonneg hLtOfLtOfLeIdentity.le _), mul_comm]
    rw [hsq] at hpi
    exact hpi
  have zetaInProof_5 := hlowImpl (R' := R'') (o' := ((Fintype.card σ : ℝ) + 3) / sc.T) (δ := ResidueFamilyEstimates.oneInProof sc 1) hH hE0 ht0Impl hMBound_6 hSup hEvalGtElim hz
    cardInProof_128 hlo hUT hLogLeU (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) hlab hAlgebraMapIffValuation
  refine artinLSeriesAct le_rfl ?_ zetaInProof_5
  have := powBoundInProof_364 hByIdentity (M := (Fintype.card σ : ℝ) + 3) (by positivity) (by linarith [hM]) htT
  linarith

end ArtinLSeries.BoxShearEstimates.RCeilPosTheory
