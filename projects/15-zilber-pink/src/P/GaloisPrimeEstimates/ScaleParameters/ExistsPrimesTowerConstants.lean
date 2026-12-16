module
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul
import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
import P.GaloisPrimeEstimates.WitnessContexts.LogBound
import P.GaloisPrimeEstimates.ScaleParameters.CardBound
import P.GaloisPrimeEstimates.TruncatedTowers.InlMemCone
import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
import P.GaloisPrimeEstimates.ResidueVariableSplitting.PowLeMatrix
import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2
import P.GaloisPrimeEstimates.ScaleParameters.DistLeMul
import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound
import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl
import P.GaloisPrimeEstimates.ScaleParameters.TruncIdentity
import P.GaloisPrimeEstimates.ScaleParameters.LogBound2
import P.GaloisPrimeEstimates.ScaleParameters.DistLePow
public import P.GaloisPrimeEstimates.ScaleParameters.InvAntiHG

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem existsPrimesTowerConstants (hH : NeZeroMeasurableConditionCondition) (hR : PrimesCardCondition) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc sc₁ : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → ParWidthFactorialBoundTestData c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (L : ℕ) (finiteTypeEqSpec : TowerConstantsImpl g L) (iA tA : ℕ), g.K ≤ 2 * L → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      L ≤ iA → iA ≤ tA → tA ≤ g.K → (∀ i, iA ≤ i → i < tA → finiteTypeEqSpec.finiteTypeEqSpec i = 1) → (∀ i, tA ≤ i → finiteTypeEqSpec.finiteTypeEqSpec i = 0) →
      finiteTypeEqSpec.n ≤ sc.n →
    ∀ (n' b k : ℕ) (z : ℝ), finiteTypeEqSpec.n ≤ n' → n' + b ≤ k → sc.T ^ c ≤ (q₀ : ℝ) ^ b →
      sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n' → k * Real.log q₀ ≤ z → z ≤ sc.T →
    ∀ (adjoinMembership powIdentityMembership : ℕ) [NeZero adjoinMembership] [NeZero powIdentityMembership], adjoinMembership = (q₀ : ℕ) ^ (n' + b) → powIdentityMembership = (q₀ : ℕ) ^ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ powIdentityMembership →
    ∀ (adjoinMembership_3 : w.AtTopMeasureCondition sc₁ adjoinMembership (g.icoIndicator iA tA)) (JB : w.AtTopMeasureCondition sc powIdentityMembership (finiteTypeEqSpec.rangeCardBound iA)),
    ∃ S : (MixedSampleSpace → ZMod powIdentityMembership) → w.A.M.F, Eqv S ∧
      (∀ X, IsUniformLocal X → (S X).firstMoment = 0) ∧
      (∀ X, IsUniformLocal X → radius (S X) ≤ 2 * Real.sqrt (2 * sc.T)) ∧
      (∀ X, IsUniformLocal X → ∀ (Δ : Type) [Fintype Δ] (Z : MixedSampleSpace → Δ) (κ : Δ → ℤ), Indep X Z → Loc Z →
        H Z ≤ sc.T ^ 10 → (∀ d, |(κ d : ℝ)| ≤ sc.T) →
        dist (S (mvPolynomialPolynomial_2 X (κ ∘ Z)) ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) (S X ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) ≤ (sc.T ^ 20)⁻¹) ∧
      (∀ X, IsUniformLocal X → ∀ (Δ : Type) (Z : MixedSampleSpace → Δ), Loc Z → H Z ≤ sc.T ^ 10 →
        -(sc.T ^ 20)⁻¹ ≤ conePairing (S X) (entropyFiltration w.A.toGaussianGeometry Z)) ∧
      (∀ X, IsUniformLocal X → conePairing (S X) (entropyFiltration w.A.toGaussianGeometry (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ≤ (sc.T ^ 20)⁻¹) ∧
      ∀ X, IsUniformLocal X →
        dist ((adjoinMembership_3.Y (fun ω => ((X ω).val : ZMod adjoinMembership)) ⊞₂
              (⌈sc.T ^ 3⌉₊ : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ⊞₂
            (JB.Y X ⊞₂ (⌈sc.T ^ 3⌉₊ : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω => (X ω).val / (q₀ : ℕ) ^ n')))
          (S X ⊞₂ (2 * ⌈sc.T ^ 3⌉₊ : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ≤
          (sc.T ^ 3)⁻¹ := by
  obtain ⟨cH, hCLeH⟩ := cardBound_6 hH
  obtain ⟨cF, hcF⟩ := inlMemCone hH hR
  obtain ⟨m, hMEqAdd⟩ : ∃ m : ℕ, m = 20 * cF + 60 := ⟨_, rfl⟩
  obtain ⟨c, hCEqAdd⟩ : ∃ c : ℕ, c = 1000 * (m + 1) * (cH + 1) * (cF + 1) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc sc₁ g hH1NeZero hSubNeSubNeZero_2 hEncardEqLtOfLeOfLt lamInProof_79 hFderivLeP hLeTransIdentity_5 depthLe_4 hByIdentity_4 hAddLeFoldl q₀ hq₀ L finiteTypeEqSpec iA tA hK expInProof_155 isIntegralInProof_182 hIABound htA hft1Impl hValueEqZero_30
    hLe_91 n' b k z hn' hk hb invAnti_2 hLogLeZ_2 hzT adjoinMembership powIdentityMembership _ _ hqA coeffInProof_55 prodMulDistribHprod adjoinMembership_3 JB
  obtain ⟨hTBound_2, coefficientNormInProof, hT0Impl, filterInProof_54, hce, hc1, hLeTransIdentity_41, hLeTransIdentity_38, hmcImpl, hMulEqMulLeMulLeft_2, hAddBound_15, hX1, isometryInProof_8, hMulEqLeMulOfOneLeRight_4, hMaxIdentity, hMvPolynomialEqBy_4, hPowIdentity_125, hLtOfMulLtMulLeft,
    hLogEqLogBound_2, hLogBound_52, he0, hGT, hm1, hMulEqDivLeIff, isHomogeneousGt, hSubmoduleGtIdentity, hTm, hee, hLeMaxOfLeLeftIdentity, hTransIdentity, hPowEqPowLtOne, hHahnSeriesIdentity, hLogBound_39, hPowIdentity_122, hPowEqOneLePow_2, hLogLeZ_3, hInvAnti_2,
    hExpEqBy_23, hSqrtBound_2, hPowEqBy_101, coefficientNormMvPolynomial, hbig, hXLePow_2, hTY, hLogEqLeLogIffExpLe, hMulEqBy_7, hMulEqLogLeSubOneOfPos, hPowEqBy_57, hPowEqPowLePowLeft_11, hPowEqBy_78, hPowEqBy_53, hMultOne, hPowEqLeTrans_25, hPowEqBy_95,
    hPowEqBy_61, hLogCard_2, hPowEqBy_62, hPowIdentity_129, hByIdentity_61, hMeasurableConditionEqBy, hIcoIndicatorIdentity, hAle, hPowEqBy_83, hPowEqBy_47, hPowEqBy_89, hAdjoinMembershipEqPow, hAdjoinMembershipEqBy, hPowEqLeTrans_4, hPowEqBy_72,
    hPowEqBy_49, hSideEqBy, hτ', hValueNonneg_27⟩ :=
    powLeLog_5 cH cF m c hMEqAdd hCEqAdd sc g hAddLeFoldl q₀ hq₀ L finiteTypeEqSpec iA tA hK expInProof_155 isIntegralInProof_182 hIABound htA hft1Impl hValueEqZero_30 hLe_91 n' b k
      z hn' hk hb invAnti_2 hLogLeZ_2 hzT adjoinMembership powIdentityMembership hqA coeffInProof_55 prodMulDistribHprod
  set T := sc.T with hTdef
  set submoduleGt_4 : ℝ := (T ^ m)⁻¹ with formHeightInProof_11
  set FrameAnalyticAtLawData : ℝ := max sc.G ((g.β * T ^ m) ^ cH) with hCoeffEqBy
  have hMonoIdentity_3 := hAddLeFoldl
  obtain ⟨⟨he, hAlgebraMapIdentity_9⟩, hOneLeMul_2, expInProof_150, hPowBound_72, hPowEqBy_8, hCardEqMulLeMulLeft_2, hScInProof_29, consValFinOne, hOneIdentity_12⟩ := hMonoIdentity_3
  let subringInProof_42 : UltrafilterTendstoAtTopRepData :=
    { ω := sc.ω, n := 1, T := T, e := submoduleGt_4, τ := g.β⁻¹, G := FrameAnalyticAtLawData, lo := sc.lo, Y := sc.Y, existsComputableEffectiveCase := sc.existsComputableEffectiveCase,
      nBound := le_rfl, hLogLeT := by simpa using hLogEqLogBound_2, tEqLeSelfPowLe := sc.tEqLeSelfPowLe, maxBound := hLeMaxOfLeLeftIdentity, valuePos := hSubmoduleGtIdentity,
      addLeLog := by rw [one_div]; exact inv_anti₀ hT0Impl hTm, valuePos_2 := inv_pos.mpr filterInProof_54, hPowBound_2 := hLogCard_2,
      hPowBound := by rw [formHeightInProof_11, div_inv_eq_mul]; exact hPowEqBy_61 }
  have hMatrixDetIdentity : Nonempty (w.AtTopMeasureCondition subringInProof_42 powIdentityMembership (g.icoIndicator iA tA)) :=
    hCLeH w subringInProof_42 g (T ^ m) hTm le_rfl
      ⟨hOneLeMul_2.trans hTm, expInProof_150.trans hTm, hPowEqBy_62, hPowEqBy_78.trans (hPowIdentity_129.trans hPowEqBy_8), hPowEqBy_78.trans (hPowIdentity_129.trans hCardEqMulLeMulLeft_2),
        hScInProof_29, hByIdentity_61 (inv_anti₀ (by positivity)
          (by rw [← pow_mul]; exact hMaxIdentity hMulEqMulLeMulLeft_2)), hOneIdentity_12⟩
      (le_max_right _ _) (inv_anti₀ (by positivity) hPowEqBy_62) le_rfl _ powIdentityMembership
      hMeasurableConditionEqBy hIcoIndicatorIdentity hAle
      (by
        show sc.Y ^ 1 * (g.β * T ^ m) ^ cH ≤ powIdentityMembership
        rw [pow_one]
        exact (mul_le_mul_of_nonneg_left (hPowEqBy_78.trans (hMvPolynomialEqBy_4 le_rfl)) (by positivity)).trans
          (hPowEqBy_101 hMulEqMulLeMulLeft_2))
      hExpEqBy_23
  obtain ⟨hAInProof_15⟩ := hMatrixDetIdentity
  obtain ⟨hTendstoDistinctAdjoinMembership, hTendstoDistinctAdjoinMembership_2⟩ := PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w adjoinMembership_3 (sc' := subringInProof_42) hSubNeSubNeZero_2.symm hH1NeZero.symm depthLe_4.symm hByIdentity_4.symm hEncardEqLtOfLeOfLt.le
    (lamInProof_79.le.trans hee) (hLeTransIdentity_5.le.trans (le_max_left _ _)) (hAlgebraMapIdentity_9.trans hFderivLeP.symm.le)
    (by
      show 10 * sc.Y ^ 1 ≤ g.β⁻¹ * adjoinMembership
      rw [pow_one, ← div_eq_inv_mul, le_div_iff₀ filterInProof_54]
      linarith only [hAdjoinMembershipEqBy])
  set V : (MixedSampleSpace → ZMod powIdentityMembership) → MixedSampleSpace → ℕ := fun X ω => (X ω).val / (q₀ : ℕ) ^ n' with hV
  set r : ℝ≥0 := (⌈T ^ 3⌉₊ : ℝ≥0) with hr
  have hr1 : 1 ≤ r := by
    have h : 0 < ⌈T ^ 3⌉₊ := Nat.ceil_pos.mpr (by positivity)
    simp only [hr]
    exact_mod_cast h
  have hPowIdentity_9 : ∀ X : MixedSampleSpace → ZMod powIdentityMembership, IsUniformLocal X →
      dist (adjoinMembership_3.Y (fun ω => ((X ω).val : ZMod adjoinMembership)) ⊞₂ r • entropyFiltration w.A.toGaussianGeometry (V X))
        (hAInProof_15.Y X ⊞₂ r • entropyFiltration w.A.toGaussianGeometry (V X)) ≤ 50 * submoduleGt_4 := by
    intro X hX
    have h := PairMemDomUpperData.AtTopMeasureCondition.distLeMul_30 w (sc := subringInProof_42) (q := powIdentityMembership) (qc := adjoinMembership) (Ω := (q₀ : ℕ) ^ n')
      (u := (q₀ : ℕ) ^ b) (v' := (q₀ : ℕ) ^ (k - (n' + b)))
      (by rw [coeffInProof_55, hqA, ← pow_add]; congr 1; omega) (by rw [hqA, pow_add]) rfl hAInProof_15 hTendstoDistinctAdjoinMembership hX
      (c := fun ω => ((X ω).val : ZMod adjoinMembership)) (fun ω => by rw [ZMod.val_natCast])
      (by
        show 10 * sc.Y ≤ g.β⁻¹ * (((q₀ : ℕ) ^ n' : ℕ) : ℝ)
        push_cast
        rw [← div_eq_inv_mul, le_div_iff₀ filterInProof_54]
        linarith only [hPowEqBy_89]) hr1
    rw [hTendstoDistinctAdjoinMembership_2] at h
    exact h
  obtain ⟨hTotalDegree_3, hTotalDegree_2⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.totalDegreeInProof w hMeasurableConditionEqBy hAInProof_15.toNeZeroSubmoduleZModDigitsData
    (n := sc.n) sc.nBound
  obtain ⟨hMonoSubmoduleGt, hMonoSubmoduleGt_2⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w JB.toNeZeroSubmoduleZModDigitsData (R' := FrameAnalyticAtLawData) (B' := FrameAnalyticAtLawData) (e' := submoduleGt_4) (τ' := g.β⁻¹)
    (ε' := submoduleGt_4) (le_max_left _ _) (le_max_left _ _) hee hAlgebraMapIdentity_9 hee
  set e' : ℝ := 120 * submoduleGt_4 with heImpl
  set G' : ℝ := 10 ^ 6 * T ^ 20 * FrameAnalyticAtLawData with hG'
  let sc' : UltrafilterTendstoAtTopRepData :=
    { ω := sc.ω, n := sc.n, T := T ^ 20, e := e', τ := g.β⁻¹, G := G', lo := sc.lo, Y := sc.Y,
      existsComputableEffectiveCase := sc.existsComputableEffectiveCase, nBound := sc.nBound, hLogLeT := sc.hLogLeT.trans hPowEqLeTrans_4, tEqLeSelfPowLe := hTBound_2.trans hPowEqLeTrans_4,
      maxBound := hPowEqBy_72, valuePos := by positivity, addLeLog := hSideEqBy, valuePos_2 := inv_pos.mpr filterInProof_54, hPowBound_2 := hτ',
      hPowBound := hValueNonneg_27 }
  set a : Fin 2 → ℕ → ℝ → ℝ≥0 := ![g.icoIndicator iA tA, finiteTypeEqSpec.rangeCardBound iA] with ha
  let J : ∀ i : Fin 2, w.NeZeroSubmoduleZModDigitsData sc'.ω powIdentityMembership sc'.n (a i) FrameAnalyticAtLawData FrameAnalyticAtLawData submoduleGt_4 sc'.τ submoduleGt_4 :=
    Fin.cases (motive := fun i => w.NeZeroSubmoduleZModDigitsData sc'.ω powIdentityMembership sc'.n (a i) FrameAnalyticAtLawData FrameAnalyticAtLawData submoduleGt_4 sc'.τ submoduleGt_4)
      hTotalDegree_3
      (Fin.cases (motive := fun i => w.NeZeroSubmoduleZModDigitsData sc'.ω powIdentityMembership sc'.n (a i.succ) FrameAnalyticAtLawData FrameAnalyticAtLawData submoduleGt_4 sc'.τ submoduleGt_4)
        hMonoSubmoduleGt finZeroElim)
  have hSumEqTrunc : (fun m μ => ∑ i : Fin 2, (fun _ => (1 : ℝ≥0)) i * a i m μ) = (finiteTypeEqSpec.trunc finiteTypeEqSpec.n).of_applyInProof := by
    rw [TowerConstantsImpl.truncIdentity_5, ← icoIndicatorIdentity finiteTypeEqSpec hK isIntegralInProof_182 hIABound htA hft1Impl hValueEqZero_30]
    funext m μ
    simp [a, Fin.sum_univ_two]
  obtain ⟨S', hS'⟩ := PairMemDomUpperData.mulEqSpan w (sc := sc') Finset.univ (N := 2) (by simp) (by norm_num) a (fun _ => 1) J
    hSubmoduleGtIdentity.le
    (by
      intro i _
      fin_cases i
      · exact ⟨hMeasurableConditionEqBy.1, hMeasurableConditionEqBy.2.1, hMeasurableConditionEqBy.2.2.1, fun m hm => hMeasurableConditionEqBy.2.2.2 m (sc.nBound.trans hm)⟩
      · exact JB.of_applyInProof)
    (by
      intro i _
      fin_cases i
      · exact hAInProof_15.supp
      · exact JB.supp)
    (fun _ _ => le_rfl)
    (fun m μ => (congrFun (congrFun hSumEqTrunc m) μ).le.trans (DepTauCardDepData.ofApplyLeOne _ m μ))
    hSubmoduleGtIdentity
    (by
      show ((2 : ℕ) : ℝ) * submoduleGt_4 + e' / 2 ≤ e'
      rw [heImpl]; push_cast; linarith only [hSubmoduleGtIdentity])
    (by
      show 60 * ((2 : ℕ) : ℝ) * submoduleGt_4 ≤ e'
      rw [heImpl]; push_cast; linarith only [hSubmoduleGtIdentity])
    hTransIdentity
    (by
      show Real.log (FrameAnalyticAtLawData / submoduleGt_4) ≤ T ^ 20
      rw [formHeightInProof_11, div_inv_eq_mul]
      have h1 : (FrameAnalyticAtLawData * T ^ m) ^ 20 ≤ sc.Y ^ 2 := hPowEqBy_61.trans sc.powBoundInProof_91
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith only [h2, hLogEqLogBound_2, hPowEqLeTrans_4, hT0Impl])
    (by
      show ((2 : ℕ) : ℝ) ≤ Real.exp (T ^ 20)
      have := Real.add_one_le_exp (T ^ 20)
      push_cast
      linarith only [this, hTBound_2, hPowEqLeTrans_4])
    (by
      show 10 ^ 5 * ((2 : ℕ) : ℝ) ^ 2 * T ^ 20 * FrameAnalyticAtLawData ≤ G'
      rw [hG']
      push_cast
      calc 10 ^ 5 * (2 : ℝ) ^ 2 * T ^ 20 * FrameAnalyticAtLawData = 4 * 10 ^ 5 * (T ^ 20 * FrameAnalyticAtLawData) := by ring
        _ ≤ 10 ^ 6 * (T ^ 20 * FrameAnalyticAtLawData) := mul_le_mul_of_nonneg_right (by norm_num) (by     positivity)
        _ = 10 ^ 6 * T ^ 20 * FrameAnalyticAtLawData := by ring)
    (by
      show 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * powIdentityMembership
      rw [← div_eq_inv_mul, le_div_iff₀ filterInProof_54]
      have h1 : (g.β * T) ^ c ≤ (g.β * T) ^ (c * (sc.n + 1)) :=
        hMvPolynomialEqBy_4 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      calc 10 * sc.Y ^ sc.n * g.β = sc.Y ^ sc.n * (10 * g.β) := by ring
        _ ≤ sc.Y ^ sc.n * (g.β * T) ^ (c * (sc.n + 1)) :=
            mul_le_mul_of_nonneg_left (hPowEqBy_83.trans h1) (by positivity)
        _ ≤ powIdentityMembership := prodMulDistribHprod)
    (hLogLeZ_3.trans hPowEqLeTrans_4)
  obtain ⟨S'', hS''⟩ := PairMemDomUpperData.AtTopMeasureCondition.existsInvAnti w hSumEqTrunc S'
  have hSYImpl : ∀ X, S'.Y X = hAInProof_15.Y X ⊞₂ JB.Y X := by
    intro X
    rw [hS', spanIdentity_67]
    simp only [one_smul]
    congr 1
    · show hTotalDegree_3.Y X = hAInProof_15.Y X
      rw [hTotalDegree_2]
    · show hMonoSubmoduleGt.Y X = JB.Y X
      rw [hMonoSubmoduleGt_2]
  have locInProof_65 : ∀ X : MixedSampleSpace → ZMod powIdentityMembership, IsUniformLocal X → Loc (V X) :=
    fun X hX => Loc.comp' hX.1 (fun x : ZMod powIdentityMembership => x.val / (q₀ : ℕ) ^ n')
  have hHV : ∀ X : MixedSampleSpace → ZMod powIdentityMembership, IsUniformLocal X → H (V X) ≤ T := fun X hX => (logBound_163 hX _).trans hLogLeZ_3
  have hPowEqOneLeMulOfOneLeOfOneLe_3 : g.β * T ^ 20 ≤ (g.β * T) ^ 20 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15 (by norm_num)) (by positivity)
  have hMulIdentity_185 : 20 * cF ≤ c := hLeTransIdentity_38 (by omega)
  have hPowEqPowMul_16 : (T ^ 20) ^ cF ≤ T ^ c := by rw [← pow_mul]; exact hMaxIdentity hMulIdentity_185
  have hPowEqBy_309 : (g.β * T ^ 20) ^ cF ≤ (g.β * T) ^ c := by
    calc (g.β * T ^ 20) ^ cF ≤ ((g.β * T) ^ 20) ^ cF := pow_le_pow_left₀ (by positivity) hPowEqOneLeMulOfOneLeOfOneLe_3 cF
      _ = (g.β * T) ^ (20 * cF) := (pow_mul _ _ _).symm
      _ ≤ (g.β * T) ^ c := hMvPolynomialEqBy_4 hMulIdentity_185
  have hMonoIdentity_25 : ParWidthFactorialBoundTestData cF sc' g := by
    refine ⟨⟨?_, le_rfl⟩, hOneLeMul_2.trans hPowEqLeTrans_4, expInProof_150.trans hPowEqLeTrans_4, hPowEqPowMul_16.trans hPowBound_72, hPowEqBy_309.trans hPowEqBy_8, hPowEqBy_309.trans hCardEqMulLeMulLeft_2,
      hScInProof_29, hByIdentity_61 (inv_anti₀ (by positivity) hPowEqPowMul_16), hOneIdentity_12⟩
    show 120 * submoduleGt_4 ≤ ((T ^ 20) ^ cF)⁻¹
    have h1 : T ^ (20 * cF + 60) ≤ T ^ m := hMaxIdentity isHomogeneousGt
    have h2 : (120 : ℝ) ≤ T ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hTBound_2 60)
    have h3 : 120 * T ^ (20 * cF) ≤ T ^ m := by
      calc 120 * T ^ (20 * cF) ≤ T ^ 60 * T ^ (20 * cF) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = T ^ (20 * cF + 60) := by ring
        _ ≤ T ^ m := h1
    rw [formHeightInProof_11, ← pow_mul, inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h3]
  have submoduleZMod_126 : ∀ X : MixedSampleSpace → ZMod powIdentityMembership, IsUniformLocal X → conePairing (S'.Y X) (entropyFiltration w.A.toGaussianGeometry (V X)) ≤ (T ^ 20)⁻¹ := by
    intro X hX
    have key : ∀ (q : ℕ) [NeZero q], q = (q₀ : ℕ) ^ k → ∀ (J : w.AtTopMeasureCondition sc' q (finiteTypeEqSpec.trunc finiteTypeEqSpec.n).of_applyInProof)
        (X : MixedSampleSpace → ZMod q), IsUniformLocal X →
        conePairing (J.Y X) (entropyFiltration w.A.toGaussianGeometry fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ 1 / sc'.T := by
      intro q _ hq J X hX
      subst hq
      refine hcF w sc' g hMonoIdentity_25 q₀ (hq₀.trans hPowEqLeTrans_4) L finiteTypeEqSpec hLe_91 ?_ k n' hn' (by omega) ?_ ?_ J X hX
      · refine expInProof_155.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have : 1 / T ^ 20 ≤ 1 / T := one_div_le_one_div_of_le hT0Impl hPowEqLeTrans_4
        show 1 - 1 / T ≤ 1 - 1 / T ^ 20
        linarith only [this]
      · show sc.Y ^ sc.n * (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k
        have h1 : (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ (g.β * T) ^ (c * (sc.n + 1)) := by
          rw [pow_mul, pow_mul]
          exact pow_le_pow_left₀ (by positivity) hPowEqBy_309 _
        calc sc.Y ^ sc.n * (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ sc.Y ^ sc.n * (g.β * T) ^ (c * (sc.n + 1)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ powIdentityMembership := prodMulDistribHprod
          _ = ((q₀ : ℕ) : ℝ) ^ k := by rw [hPowIdentity_122]
      · show ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp (T ^ 20)
        rw [← hPowIdentity_122]
        exact hExpEqBy_23.trans (Real.exp_le_exp.mpr hPowEqLeTrans_4)
    have h := key powIdentityMembership coeffInProof_55 S'' X hX
    rw [hS''] at h
    simpa [one_div] using h
  refine ⟨S'.Y, S'.eqv, fun X hX => S'.mean X hX, ?_, ?_, ?_, submoduleZMod_126, ?_⟩
  ·
    intro X hX
    have h := PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w S' hX
    have transvectionInProof_6 : rangeIoi sc'.n (fun m μ => ∑ i ∈ Finset.univ, (fun _ => (1 : ℝ≥0)) i * a i m μ)
        (fun m μ => ∑ i ∈ Finset.univ, (fun _ => (1 : ℝ≥0)) i * a i m μ) ≤ T := by
      rw [hSumEqTrunc]
      exact (rangeIoiLeMul_2 (DepTauCardDepData.ofApply_2 _) (DepTauCardDepData.ofApplyLeOne _) S''.of_applyInProof.1).trans hMulEqBy_7
    have hErrBound : 100 * sc'.e * sc'.T ≤ 1 := by
      show 100 * e' * T ^ 20 ≤ 1
      rw [heImpl, show 100 * (120 * submoduleGt_4) * T ^ 20 = 12000 * submoduleGt_4 * T ^ 20 by ring]
      exact hXLePow_2 (by omega) (by norm_num) (by norm_num) hSubmoduleGtIdentity.le le_rfl
    have h2 : radius (S'.Y X) ^ 2 ≤ 8 * T := by
      have := (abs_le.mp h).2
      linarith only [this, transvectionInProof_6, hErrBound, coefficientNormInProof]
    have h3 : Real.sqrt (8 * T) = 2 * Real.sqrt (2 * T) := by
      rw [show (8 : ℝ) * T = 2 ^ 2 * (2 * T) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [← h3, ← Real.sqrt_sq (valueNonneg (S'.Y X))]
    exact Real.sqrt_le_sqrt h2
  ·
    intro X hX Δ _ Z κ hXZ hZImpl hHZ hκ
    have hq4 : 4 * T * g.β ≤ powIdentityMembership := by
      have h1 : (g.β * T) ^ 2 ≤ (g.β * T) ^ c := hMvPolynomialEqBy_4 (by omega)
      have h2 : sc.Y * (g.β * T) ^ c ≤ powIdentityMembership := hPowEqBy_101 le_rfl
      have h3 : (g.β * T) ^ c ≤ sc.Y * (g.β * T) ^ c := le_mul_of_one_le_left (by positivity) hHahnSeriesIdentity
      have h4 : 4 * T * g.β ≤ (g.β * T) ^ 2 := by
        rw [sq]; nlinarith only [hX1, isometryInProof_8, hTBound_2, filterInProof_54, hMulEqLeMulOfOneLeRight_4]
      linarith only [h1, h2, h3, h4]
    have h := PairMemDomUpperData.AtTopMeasureCondition.distLeMul_9 w S' hX hZImpl hXZ
      (hHZ.trans ((hMaxIdentity (show 10 ≤ 20 by norm_num)).trans hPowEqBy_72)) κ (fun d => by
        refine (hκ d).trans ?_
        show T ≤ g.β⁻¹ * powIdentityMembership / 4
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← div_eq_inv_mul, le_div_iff₀ filterInProof_54]
        linarith only [hq4])
    refine h.trans ?_
    show 50 * e' ≤ (T ^ 20)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), heImpl,
      show 50 * (120 * submoduleGt_4) * T ^ 20 = 6000 * submoduleGt_4 * T ^ 20 by ring]
    exact hXLePow_2 (by omega) (by norm_num) (by norm_num) hSubmoduleGtIdentity.le le_rfl
  ·
    intro X hX Δ Z hZImpl hHZ
    have h := PairMemDomUpperData.AtTopMeasureCondition.mulLeMatrix w S' hX hZImpl (hHZ.trans (hMaxIdentity (show 10 ≤ 20 by norm_num)))
    refine le_trans ?_ h
    apply neg_le_neg
    show 100 * e' * T ^ 20 ≤ (T ^ 20)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), heImpl,
      show 100 * (120 * submoduleGt_4) * T ^ 20 * T ^ 20 = 12000 * submoduleGt_4 * T ^ 40 by ring]
    exact hXLePow_2 (by omega) (by norm_num) (by norm_num) hSubmoduleGtIdentity.le le_rfl
  ·
    intro X hX
    have hA2 : radius (hAInProof_15.Y X) ^ 2 ≤ T + 1 := by
      have h := (abs_le.mp (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w hAInProof_15 hX)).2
      have hg : rangeIoi subringInProof_42.n (g.icoIndicator iA tA) (g.icoIndicator iA tA) ≤ T := by
        refine (rangeIoiLeMul_2 hIcoIndicatorIdentity hAle hMeasurableConditionEqBy.1).trans ?_
        show ((1 : ℕ) : ℝ) * (g.K * g.η) ≤ T
        rw [Nat.cast_one, one_mul]; exact hMulEqLogLeSubOneOfPos
      have hErrBound : 100 * subringInProof_42.e * subringInProof_42.T ≤ 1 := by
        show 100 * submoduleGt_4 * T ≤ 1
        have := hXLePow_2 (j := 1) (C := 100) (by omega) (by norm_num) (by norm_num) hSubmoduleGtIdentity.le le_rfl
        simpa using this
      linarith only [h, hg, hErrBound]
    have hB2 : radius (JB.Y X) ^ 2 ≤ T + 1 := by
      have h := (abs_le.mp (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w JB hX)).2
      have hLamConditionEqBy : g.LamCondition (finiteTypeEqSpec.rangeCardBound iA) := by
        rw [← finiteTypeEqSpec.ofApplyIdentity (hIABound.trans htA)]; exact DepTauCardDepData.ofApply_2 _
      have hBle : ∀ m μ, finiteTypeEqSpec.rangeCardBound iA m μ ≤ 1 := by
        rw [← finiteTypeEqSpec.ofApplyIdentity (hIABound.trans htA)]; exact DepTauCardDepData.ofApplyLeOne _
      have hg : rangeIoi sc.n (finiteTypeEqSpec.rangeCardBound iA) (finiteTypeEqSpec.rangeCardBound iA) ≤ T :=
        (rangeIoiLeMul_2 hLamConditionEqBy hBle JB.of_applyInProof.1).trans hMulEqBy_7
      have hErrBound : 100 * sc.e * sc.T ≤ 1 := by
        have := hXLePow_2 (j := 1) (C := 100) (by omega) (by norm_num) (by norm_num) he0.le he
        simpa using this
      linarith only [h, hg, hErrBound]
    have hΔ : conePairing (hAInProof_15.Y X ⊞₂ JB.Y X) (entropyFiltration w.A.toGaussianGeometry (V X)) - conePairing (hAInProof_15.Y X) (entropyFiltration w.A.toGaussianGeometry (V X)) -
        conePairing (JB.Y X) (entropyFiltration w.A.toGaussianGeometry (V X)) ≤ 3 * (T ^ 20)⁻¹ := by
      have h1 : conePairing (hAInProof_15.Y X ⊞₂ JB.Y X) (entropyFiltration w.A.toGaussianGeometry (V X)) ≤ (T ^ 20)⁻¹ := by
        rw [← hSYImpl X]; exact submoduleZMod_126 X hX
      have h2 := PairMemDomUpperData.AtTopMeasureCondition.mulLeMatrix w hAInProof_15 hX (locInProof_65 X hX) (hHV X hX)
      have h3 := PairMemDomUpperData.AtTopMeasureCondition.mulLeMatrix w JB hX (locInProof_65 X hX) (hHV X hX)
      have h2' : 100 * subringInProof_42.e * subringInProof_42.T ≤ (T ^ 20)⁻¹ := by
        show 100 * submoduleGt_4 * T ≤ (T ^ 20)⁻¹
        rw [inv_eq_one_div, le_div_iff₀ (by positivity),
          show 100 * submoduleGt_4 * T * T ^ 20 = 100 * submoduleGt_4 * T ^ 21 by ring]
        exact hXLePow_2 (by omega) (by norm_num) (by norm_num) hSubmoduleGtIdentity.le le_rfl
      have h3Impl : 100 * sc.e * sc.T ≤ (T ^ 20)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (by positivity),
          show 100 * sc.e * T * T ^ 20 = 100 * sc.e * T ^ 21 by ring]
        exact hXLePow_2 (hLeTransIdentity_38 (by omega)) (by norm_num) (by norm_num) he0.le he
      linarith only [h1, h2, h3, h2', h3Impl]
    have hM := distLePow_22 (hAInProof_15.Y X) (JB.Y X) (entropyFiltration w.A.toGaussianGeometry (V X)) hTBound_2 hA2 hB2 hΔ
    have hC := hPowIdentity_9 X hX
    rw [hSYImpl X]
    have hsplit : dist ((adjoinMembership_3.Y (fun ω => ((X ω).val : ZMod adjoinMembership)) ⊞₂ r • entropyFiltration w.A.toGaussianGeometry (V X)) ⊞₂
          (JB.Y X ⊞₂ r • entropyFiltration w.A.toGaussianGeometry (V X)))
        ((hAInProof_15.Y X ⊞₂ r • entropyFiltration w.A.toGaussianGeometry (V X)) ⊞₂ (JB.Y X ⊞₂ r • entropyFiltration w.A.toGaussianGeometry (V X))) ≤ 50 * submoduleGt_4 := by
      refine (distBound _ _ _ _).trans ?_
      rw [dist_self, add_zero]; exact hC
    have hLamEqZeroLe : 50 * submoduleGt_4 ≤ (T ^ 3)⁻¹ / 2 := by
      rw [inv_eq_one_div, div_div, le_div_iff₀ (by positivity),
        show 50 * submoduleGt_4 * (T ^ 3 * 2) = 100 * submoduleGt_4 * T ^ 3 by ring]
      exact hXLePow_2 (by omega) (by norm_num) (by norm_num) hSubmoduleGtIdentity.le le_rfl
    calc _ ≤ _ := dist_triangle _ ((hAInProof_15.Y X ⊞₂ r • entropyFiltration w.A.toGaussianGeometry (V X)) ⊞₂
            (JB.Y X ⊞₂ r • entropyFiltration w.A.toGaussianGeometry (V X))) _
      _ ≤ 50 * submoduleGt_4 + (T ^ 3)⁻¹ / 2 := add_le_add hsplit hM
      _ ≤ (T ^ 3)⁻¹ := by linarith only [hLamEqZeroLe]

end ZeroFreeHalfPlane
