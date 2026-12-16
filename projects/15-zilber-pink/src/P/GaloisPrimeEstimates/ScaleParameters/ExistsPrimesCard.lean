module
public import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl
public import P.GaloisPrimeEstimates.ScaleParameters.ScIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsPrimesTowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.UniformBoundsNonneg
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeSqrt
public import P.GaloisPrimeEstimates.ScaleParameters.SubmoduleZMod
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.GaloisPrimeEstimates.ScaleParameters.SpanGt
public import P.GaloisPrimeEstimates.ScaleParameters.SpanLePow
public import P.GaloisPrimeEstimates.ScaleParameters.LogLeBasisDerivation
public import P.GaloisPrimeEstimates.ScaleParameters.LogLePow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem existsPrimesCard (hH : NeZeroMeasurableConditionCondition) (hC : CardBelowCondition) (hR : PrimesCardCondition) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc sc₁ : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → ParWidthFactorialBoundTestData c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (L : ℕ) (finiteTypeEqSpec : σ → TowerConstantsImpl g L) (iA tA : σ → ℕ), g.K ≤ 2 * L →
      Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, L ≤ iA α ∧ iA α ≤ tA α ∧ tA α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < tA α → (finiteTypeEqSpec α).finiteTypeEqSpec i = 1) → (∀ α i, tA α ≤ i → (finiteTypeEqSpec α).finiteTypeEqSpec i = 0) →
      (∀ α, (finiteTypeEqSpec α).n ≤ sc.n) →
    ∀ (n' : σ → ℕ) (b k : ℕ) (z : ℝ), (∀ α, (finiteTypeEqSpec α).n ≤ n' α) → (∀ α, n' α + b ≤ k) →
      (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ b → (∀ α, sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n' α) →
      k * Real.log q₀ ≤ z → z ≤ sc.T →
    ∀ (adjoinMembership : σ → ℕ) [∀ α, NeZero (adjoinMembership α)] (powIdentityMembership : ℕ) [NeZero powIdentityMembership],
      (∀ α, adjoinMembership α = (q₀ : ℕ) ^ (n' α + b)) → powIdentityMembership = (q₀ : ℕ) ^ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ powIdentityMembership →
    ∀ (adjoinMembership_3 : ∀ α, w.AtTopMeasureCondition sc₁ (adjoinMembership α) (g.icoIndicator (iA α) (tA α)))
      (JB : ∀ α, w.AtTopMeasureCondition sc powIdentityMembership ((finiteTypeEqSpec α).rangeCardBound (iA α))) (R DA basisDerivation_2 ε : ℝ),
      w.GenusTailGtCondition adjoinMembership_3 R DA ε → w.GenusTailGtCondition JB R basisDerivation_2 ε → 1 ≤ R → R ^ c ≤ g.β → DA ≤ sc.G → basisDerivation_2 ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (valuationSubringInProof_6 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ valuationSubringInProof_6 P) →
      (∀ P, 0 ≤ valuationSubringInProof_6 P) →
      ∑ P ∈ Ps, Real.log P * ∑ α,
          ((g.leRfl (iA α) (tA α)).mvPolynomialInProof_4 (g.β * Real.exp (tA α * g.η)) (s α P) P +
            ((finiteTypeEqSpec α).cardBoundLeRfl (iA α)).mvPolynomialInProof_4 (g.β * Real.exp (iA α * g.η)) (s α P) P - s α P * Real.log P) ≤
        DA + basisDerivation_2 + Fintype.card σ * ∑ P ∈ Ps, Real.log P *
          (g.β / sc.T + 300 * ε * valuationSubringInProof_6 P * Real.sqrt z + valuationSubringInProof_6 P / sc.T) + Fintype.card σ * g.β := by
  obtain ⟨mvPolynomialBound, hOneIdentity_19⟩ := hC
  obtain ⟨cN, hName⟩ := existsPrimesTowerConstants hH hR
  obtain ⟨spanBoundSubmodule, dualCondition_6⟩ := scIdentity_2 (mvPolynomialBound + 1) (by omega)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, c₀ = 200 * (mvPolynomialBound + 3) * (mvPolynomialBound + 3) := ⟨_, rfl⟩
  obtain ⟨c, hH'T_12, hC2Nonneg, hValuationBoundEqIteEqRight, hH'T_15⟩ : ∃ c : ℕ, c₀ ≤ c ∧ 20 * mvPolynomialBound + 20 ≤ c ∧ spanBoundSubmodule ≤ c ∧ cN ≤ c :=
    ⟨c₀ + spanBoundSubmodule + cN + 20 * mvPolynomialBound + 20, by omega, by omega, by omega, by omega⟩
  refine ⟨c, ?_⟩
  intro w sc sc₁ g h1 hω hT he hτ hG hlo hY invLeInv q₀ hq₀ σ _ _ hσ L finiteTypeEqSpec iA tA hK expInProof_155 hIABound hft1Impl hValueEqZero_30 hLe_91
    n' b k z hn' hk hb absNormInProof_4 hLogLeZ_2 hzT adjoinMembership _ powIdentityMembership _ hqA coeffInProof_55 hnAdjoinMembership adjoinMembership_3 JB R DA basisDerivation_2 ε absoluteValueInProof_13 logHeightInProof_8 hR1 hPowBound_112 hDA hbal hε0 hSubMemPow
    Ps hPs s valuationSubringInProof_6 hs hValuationSubringBound_2 hValuationSubringNonneg_2
  rcases isEmpty_or_nonempty σ with valuationCondition_93 | hHahnSeriesDistinct
  ·
    have hA0Impl := GenusTailGtCondition.valueNonneg_3 w absoluteValueInProof_13
    have hB0 := GenusTailGtCondition.valueNonneg_3 w logHeightInProof_8
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, Fintype.card_eq_zero,
      Nat.cast_zero, zero_mul, add_zero]
    linarith
  have hCIdentity_3 : spanBoundSubmodule ≤ c := by nlinarith
  have cardInProof_126 : cN ≤ c := by nlinarith
  obtain ⟨sc', hScH'Y_2, hScH'Y_10, hScH'Y, h'Y, h'T, hScH'Y_9, hScH'Y_5, hScH'Y_3, h'e, hScH'Y_7, hScH'Y_8, hScH'Y_4, hScH'Y_6⟩ :=
    dualCondition_6 sc g (ParWidthFactorialBoundTestData.mono hCIdentity_3 invLeInv)
  obtain ⟨scInProof_3, hH'T_9, hH'T_13, hH'T_14, hH'T_7, hH'T_18, hH'T_5, hH'T_11, hH'T_17, hH'T_6, hH'T_10, hH'T_16, hH'T_4, hH'T_8⟩ :=
    dualCondition_6 sc₁ g (ParWidthFactorialBoundTestData.mono hCIdentity_3 (ParWidthFactorialBoundTestData.unfoldInProof invLeInv hω hT he hτ hlo hY))
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith only [sc.tEqLeSelfPowLe]
  have hScEqHT : (1 : ℝ) ≤ sc'.T := by rw [h'T]; exact one_le_pow₀ coefficientNormInProof
  have hOneLePowIdentity_9 : (1 : ℝ) ≤ scInProof_3.T := by rw [hH'T_18, hT]; exact one_le_pow₀ coefficientNormInProof
  have hTT' : sc.T ≤ sc'.T := by rw [h'T]; exact le_self_pow₀ coefficientNormInProof (by norm_num)
  have hLeSelfPowIdentity_8 : sc₁.T ≤ scInProof_3.T := by rw [hH'T_18, hT]; exact le_self_pow₀ coefficientNormInProof (by norm_num)
  have hee' : sc.e ≤ sc'.e := le_trans (le_mul_of_one_le_left sc.valuePos.le (one_le_pow₀ hScEqHT)) hScH'Y_7
  have hLeTransIdentity_104 : sc₁.e ≤ scInProof_3.e := le_trans (le_mul_of_one_le_left sc₁.valuePos.le (one_le_pow₀ hOneLePowIdentity_9)) hH'T_10
  have hGG' : sc.G ≤ sc'.G :=
    le_trans (le_mul_of_one_le_left (by linarith only [sc.tEqLeSelfPowLe, sc.maxBound]) (one_le_pow₀ hScEqHT)) hScH'Y_8
  have hH'T_3 : sc₁.G ≤ scInProof_3.G :=
    le_trans (le_mul_of_one_le_left (by linarith only [sc₁.tEqLeSelfPowLe, sc₁.maxBound]) (one_le_pow₀ hOneLePowIdentity_9)) hH'T_16
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) invLeInv.2.2.2.1
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hY0Impl : (0 : ℝ) ≤ sc.Y := by linarith only [sc.logLe]
  have hc2Impl : 2 ≤ c * (sc.n + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hc1 : 1 ≤ c := by omega
  have hTendstoEqBy : ∀ x : ℝ, 0 ≤ x → 10 * x ≤ g.β⁻¹ * (x * (g.β * sc.T) ^ 2) := by
    intro x hx
    have hb0Impl : 0 < g.β := g.hValuePos
    have : g.β⁻¹ * (x * (g.β * sc.T) ^ 2) = x * (g.β * sc.T ^ 2) := by field_simp
    rw [this]
    have hPowEqLeSelfPow_7 : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith only [sc.tEqLeSelfPowLe]
    have hT2Impl : (10 : ℝ) ≤ g.β * sc.T ^ 2 := by nlinarith only [hAddBound_15, hPowEqLeSelfPow_7]
    nlinarith only [hx, hT2Impl, mul_le_mul_of_nonneg_left hT2Impl hx]
  have hScEqBy_5 : 10 * sc'.Y ^ sc'.n ≤ sc'.τ * powIdentityMembership := by
    rw [h'Y, hScH'Y_10]
    calc 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ 2) := hTendstoEqBy _ (pow_nonneg hY0Impl _)
      _ ≤ g.β⁻¹ * powIdentityMembership := by
          gcongr
          exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149 hc2Impl) (pow_nonneg hY0Impl _)) hnAdjoinMembership
      _ ≤ sc'.τ * powIdentityMembership := by gcongr
  have hAdjoinMembershipEqPow_2 : ∀ α, (adjoinMembership α : ℝ) = (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b := fun α => by
    rw [hqA α]; push_cast; ring
  have hAdjoinMembershipEqBy : ∀ α, sc.Y * (g.β * sc.T) ^ 2 ≤ adjoinMembership α := fun α => by
    rw [hAdjoinMembershipEqPow_2 α]
    have h1 : g.β * sc.T ≤ (g.β * sc.T) ^ (c) := le_self_pow₀ logInProof_149 (by omega)
    have h2 := le_trans h1 hb
    have h3 := absNormInProof_4 α
    calc sc.Y * (g.β * sc.T) ^ 2 = (sc.Y * (g.β * sc.T)) * (g.β * sc.T) := by ring
      _ ≤ (sc.Y * (g.β * sc.T) ^ (c)) * (q₀ : ℝ) ^ b := by
          gcongr
      _ ≤ (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b := by gcongr
  have hCardIdentity_26 : ∀ α, 10 * scInProof_3.Y ^ scInProof_3.n ≤ scInProof_3.τ * adjoinMembership α := fun α => by
    rw [hH'T_7, hH'T_13, h1, hY, pow_one]
    calc 10 * sc.Y ≤ g.β⁻¹ * (sc.Y * (g.β * sc.T) ^ 2) := hTendstoEqBy _ hY0Impl
      _ ≤ g.β⁻¹ * adjoinMembership α := by gcongr; exact hAdjoinMembershipEqBy α
      _ ≤ scInProof_3.τ * adjoinMembership α := by gcongr
  have hA' : ∀ α, ∃ J' : w.AtTopMeasureCondition scInProof_3 (adjoinMembership α) (g.icoIndicator (iA α) (tA α)), J'.Y = (adjoinMembership_3 α).Y := fun α =>
    PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (adjoinMembership_3 α) hH'T_9 hH'T_13 hH'T_14 hH'T_7 hLeSelfPowIdentity_8 hLeTransIdentity_104 hH'T_3 hH'T_5 (hCardIdentity_26 α)
  choose hAInProof_15 hMatrixDetIdentity using hA'
  have hB' : ∀ α, ∃ J' : w.AtTopMeasureCondition sc' powIdentityMembership ((finiteTypeEqSpec α).rangeCardBound (iA α)), J'.Y = (JB α).Y := fun α =>
    PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (JB α) hScH'Y_2 hScH'Y_10 hScH'Y h'Y hTT' hee' hGG' hScH'Y_9 hScEqBy_5
  choose adjoinMembership_35 hAdjoinMembershipEqBy_2 using hB'
  have hSA : ∀ α, ∃ J' : w.AtTopMeasureCondition scInProof_3 (adjoinMembership α) (g.leRfl (iA α) (tA α)).of_applyInProof, J'.Y = (adjoinMembership_3 α).Y := fun α => by
    obtain ⟨J', hJ'⟩ := PairMemDomUpperData.AtTopMeasureCondition.existsSc w (hAInProof_15 α) (g.leRflEqIcoIndicator (hIABound α).2.2).symm
    exact ⟨J', hJ'.trans (hMatrixDetIdentity α)⟩
  choose hAInProof_17 hAInProof_16 using hSA
  have hSB : ∀ α, ∃ J' : w.AtTopMeasureCondition sc' powIdentityMembership ((finiteTypeEqSpec α).cardBoundLeRfl (iA α)).of_applyInProof, J'.Y = (JB α).Y := fun α => by
    obtain ⟨J', hJ'⟩ := PairMemDomUpperData.AtTopMeasureCondition.existsSc w (adjoinMembership_35 α)
      ((finiteTypeEqSpec α).ofApplyIdentity (le_trans (hIABound α).2.1 (hIABound α).2.2)).symm
    exact ⟨J', hJ'.trans (hAdjoinMembershipEqBy_2 α)⟩
  choose hBInProof_10 hBInProof_9 using hSB
  set N : ℕ := ⌈sc'.T ^ mvPolynomialBound⌉₊ with hN
  obtain ⟨E, -, -, hE, -⟩ := finsuppIdentity (σ × Fin N → ZMod powIdentityMembership) ∅
  set IsOpenIsConnectedCondition : σ × Fin N → MixedSampleSpace → ZMod powIdentityMembership := fun k ω => E ω k with hLc
  have hGt_23 : IsUniformLocal fun ω k => IsOpenIsConnectedCondition k ω := hE
  set Ω : σ → ℕ := fun α => (q₀ : ℕ) ^ n' α with mvPowerSeriesPderiv
  haveI algebraMapInProof_153 : ∀ α, NeZero (powIdentityMembership / adjoinMembership α) := fun α => ⟨(Nat.div_pos (by rw [hqA α, coeffInProof_55]; exact Nat.pow_le_pow_right q₀.2.pos (hk α))
    (NeZero.pos _)).ne'⟩
  set ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A := suppIntegralIdentity Ps (fun P => boxSum Finset.univ fun k : σ × Fin N =>
      (s k.1 P).toNNReal • entropyFiltration w.A.toGaussianGeometry
        (fun ω => (((IsOpenIsConnectedCondition k ω).val : ZMod (P : ℕ)), (IsOpenIsConnectedCondition k ω).val / Ω k.1, (0 : Fin 1)))) with hν
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := by linarith only [sc.tEqLeSelfPowLe]
  have hcCImpl : 20 * mvPolynomialBound + 1 ≤ c := by omega
  have hAddIdentity_172 : 20 * mvPolynomialBound ≤ c * (sc.n + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have hIsClosedEqPreimage : sc'.T ^ mvPolynomialBound ≤ (g.β * sc.T) ^ (c) := by
    rw [h'T, ← pow_mul]
    exact le_trans (pow_le_pow_left₀ hLtOfLtOfLeIdentity.le (le_mul_of_one_le_left hLtOfLtOfLeIdentity.le hAddBound_15) _)
      (pow_le_pow_right₀ logInProof_149 (by omega))
  have hHahnSeriesIdentity : (1 : ℝ) ≤ sc.Y := by linarith only [sc.logLe]
  have hPowEqOneLePow_2 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hσ' : (Fintype.card σ : ℝ) ≤ sc'.T := le_trans hσ hTT'
  have hfB : ∀ α i, ((finiteTypeEqSpec α).cardBoundLeRfl (iA α)).f i ≤ sc'.n := by
    intro α i
    rw [hScH'Y_10]
    simp only [TowerConstantsImpl.cardBoundLeRfl, TowerConstantsImpl.cardBound_2]
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (le_trans ((finiteTypeEqSpec α).anti (Nat.zero_le i)) (hLe_91 α))
    · exact Nat.zero_le _
  have hBelowEqBy : ∀ α, ((finiteTypeEqSpec α).cardBoundLeRfl (iA α)).BelowInProof (g.β * Real.exp (iA α * g.η)) := by
    intro α i _ _ hf
    simp only [TowerConstantsImpl.cardBoundLeRfl] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * g.η ≤ (iA α : ℝ) * g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) g.hValuePos_2.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) g.hValuePos.le
    · exact absurd rfl hf
  have hScEqBy_10 : ∀ _ : σ, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ mvPolynomialBound ≤ powIdentityMembership := by
    intro _
    rw [h'Y, hScH'Y_10, h'T]
    have hb20 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15 (by norm_num)) (by positivity)
    have : (g.β * sc.T ^ 20) ^ mvPolynomialBound ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) :=
      le_trans (pow_le_pow_left₀ (mul_pos g.hValuePos (by positivity)).le hb20 mvPolynomialBound)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ logInProof_149 hAddIdentity_172)
    exact le_trans (mul_le_mul_of_nonneg_left this (pow_nonneg hY0Impl _)) hnAdjoinMembership
  have hLogLeZ_3 : ∀ _ : σ, Real.log powIdentityMembership ≤ z := by
    intro _; rw [coeffInProof_55]; push_cast; rw [Real.log_pow]; exact hLogLeZ_2
  have hz0Impl : 0 ≤ z := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hPowEqOneLePow_2)) hLogLeZ_2
  have hZMembership_3 : z ≤ sc'.T := le_trans hzT hTT'
  have isOfFinAddOrderInProof_5 : R ≤ sc'.G :=
    calc R ≤ R ^ (c) := le_self_pow₀ hR1 (by omega)
      _ ≤ g.β := hPowBound_112
      _ ≤ g.β * sc'.T := le_mul_of_one_le_right g.hValuePos.le hScEqHT
      _ ≤ (g.β * sc'.T) ^ (mvPolynomialBound + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hAddBound_15 hScEqHT) (by omega)
      _ ≤ sc'.G := hScH'Y_4
  have hBasisDerivationEqLeTrans : basisDerivation_2 ≤ sc'.G := le_trans hbal hGG'
  have hOneBound_33 : ∀ α, 1 ≤ Ω α := fun α => Nat.one_le_pow _ _ q₀.2.pos
  have hFinrankIdentity_8 : ∀ α, (Ω α : ℝ) = (q₀ : ℝ) ^ n' α := fun α => by simp [mvPowerSeriesPderiv]
  have hScIdentity_9 : ∀ α, sc'.T ^ mvPolynomialBound ≤ Ω α := fun α => by
    rw [hFinrankIdentity_8 α]
    exact le_trans hIsClosedEqPreimage (le_trans (le_mul_of_one_le_left (by positivity) hHahnSeriesIdentity) (absNormInProof_4 α))
  have hAevalIdentity_12 : ∀ α, (Ω α : ℝ) * sc'.T ^ mvPolynomialBound ≤ powIdentityMembership := fun α => by
    rw [hFinrankIdentity_8 α, coeffInProof_55]; push_cast
    calc (q₀ : ℝ) ^ n' α * sc'.T ^ mvPolynomialBound ≤ (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b :=
          mul_le_mul_of_nonneg_left (le_trans hIsClosedEqPreimage hb) (by positivity)
      _ = (q₀ : ℝ) ^ (n' α + b) := by rw [pow_add]
      _ ≤ (q₀ : ℝ) ^ k := pow_le_pow_right₀ hPowEqOneLePow_2 (hk α)
  have hScEqLeTrans_4 : ∀ P ∈ Ps, (P : ℝ) ≤ sc'.T := fun P hP => le_trans (hPs P hP) hTT'
  have hs' : ∀ α P, s α P = 0 ∨ g.β / sc'.T ≤ s α P ∧ s α P ≤ g.β * sc'.T := by
    intro α P
    rcases hs α P with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨le_trans (div_le_div_of_nonneg_left g.hValuePos.le hLtOfLtOfLeIdentity hTT') h1,
        le_trans h2 (mul_le_mul_of_nonneg_left hTT' g.hValuePos.le)⟩
  have cardInProof_125 : sc'.T ^ mvPolynomialBound ≤ N := Nat.le_ceil _
  have hMulMemO : (N : ℝ) ≤ g.β := by
    have h1 : (N : ℝ) < sc'.T ^ mvPolynomialBound + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ sc'.T ^ mvPolynomialBound := one_le_pow₀ hScEqHT
    have h3 : sc'.T ^ mvPolynomialBound * sc.T ≤ sc.T ^ (c) := by
      rw [h'T, ← pow_mul, ← pow_succ]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
    have h4 : 2 * sc'.T ^ mvPolynomialBound ≤ sc'.T ^ mvPolynomialBound * sc.T := by nlinarith only [h2, sc.tEqLeSelfPowLe]
    linarith only [h1, h2, h3, h4, invLeInv.2.2.2.1]
  have logInProof_152 : ∀ _ : σ, Real.log ((1 : ℕ) : ℝ) ≤ z := fun _ => by simp [hz0Impl]
  have hPolynomialIdentity_2 : IsUniformLocal fun ω (k : σ × Fin N) => (IsOpenIsConnectedCondition k ω, (0 : Fin 1)) := by
    have := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hGt_23 (Equiv.piCongrRight fun _ : σ × Fin N => (Equiv.prodUnique (ZMod powIdentityMembership) (Fin 1)).symm)
    exact this
  have hScIdentity_14 : scInProof_3.T = sc'.T := by rw [hH'T_18, h'T, hT]
  have hfA : ∀ α i, (g.leRfl (iA α) (tA α)).f i ≤ scInProof_3.n := by
    intro α i; rw [hH'T_13, h1]; simp only [TendstoFinsetSumCondition.leRfl]; split_ifs <;> omega
  have hLeRflEqBy : ∀ α, (g.leRfl (iA α) (tA α)).BelowInProof (g.β * Real.exp (tA α * g.η)) := by
    intro α i _ _ hf
    simp only [TendstoFinsetSumCondition.leRfl] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * g.η ≤ (tA α : ℝ) * g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi.2) g.hValuePos_2.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) g.hValuePos.le
    · exact absurd rfl hf
  have hAdjoinMembershipEqBy_3 : ∀ α, scInProof_3.Y ^ scInProof_3.n * (g.β * scInProof_3.T) ^ mvPolynomialBound ≤ adjoinMembership α := by
    intro α
    rw [hH'T_7, hH'T_13, h1, hY, pow_one, hScIdentity_14, hAdjoinMembershipEqPow_2 α]
    have hb20 : (g.β * sc'.T) ^ mvPolynomialBound ≤ (g.β * sc.T) ^ (c) := by
      rw [h'T]
      have : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15 (by norm_num)) (by positivity)
      exact le_trans (pow_le_pow_left₀ (mul_pos g.hValuePos (by positivity)).le this mvPolynomialBound)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ logInProof_149 (by omega))
    have hYDvdQ : sc.Y ≤ (q₀ : ℝ) ^ n' α :=
      le_trans (le_mul_of_one_le_right hY0Impl (one_le_pow₀ logInProof_149)) (absNormInProof_4 α)
    exact mul_le_mul hYDvdQ (le_trans hb20 hb) (by positivity) (by positivity)
  have hLogEqBy_65 : ∀ α, Real.log (adjoinMembership α) ≤ z := by
    intro α
    rw [hqA α]; push_cast; rw [Real.log_pow]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk α) (Real.log_nonneg hPowEqOneLePow_2)) hLogLeZ_2
  have hH'T : R ≤ scInProof_3.G :=
    calc R ≤ R ^ (c) := le_self_pow₀ hR1 (by omega)
      _ ≤ g.β := hPowBound_112
      _ ≤ g.β * scInProof_3.T := le_mul_of_one_le_right g.hValuePos.le hOneLePowIdentity_9
      _ ≤ (g.β * scInProof_3.T) ^ (mvPolynomialBound + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hAddBound_15 hOneLePowIdentity_9) (by omega)
      _ ≤ scInProof_3.G := hH'T_4
  have hLeTransIdentity_116 : DA ≤ scInProof_3.G := le_trans (hG ▸ hDA) hH'T_3
  have hScIdentity_12 : ∀ α, (Ω α : ℝ) * scInProof_3.T ^ mvPolynomialBound ≤ adjoinMembership α := fun α => by
    rw [hFinrankIdentity_8 α, hAdjoinMembershipEqPow_2 α, hScIdentity_14]
    exact mul_le_mul_of_nonneg_left (le_trans hIsClosedEqPreimage hb) (by positivity)
  have hdvd : ∀ α, adjoinMembership α ∣ powIdentityMembership := fun α => by rw [hqA α, coeffInProof_55]; exact pow_dvd_pow _ (hk α)
  have hmul : ∀ α, adjoinMembership α * (powIdentityMembership / adjoinMembership α) = powIdentityMembership := fun α => Nat.mul_div_cancel' (hdvd α)
  have hLogEqLogNatCastNonneg : ∀ α, Real.log ((powIdentityMembership / adjoinMembership α : ℕ) : ℝ) ≤ z := fun α => by
    have h0 : (0 : ℝ) < ((powIdentityMembership / adjoinMembership α : ℕ) : ℝ) := by exact_mod_cast NeZero.pos _
    refine le_trans (Real.log_le_log h0 (by exact_mod_cast Nat.div_le_self _ _)) (hLogLeZ_3 α)
  have hSuppLogBound : IsUniformLocal fun ω (k : σ × Fin N) => (submoduleZMod_67 (adjoinMembership k.1) (IsOpenIsConnectedCondition k) ω, submoduleInProof_254 (adjoinMembership k.1) (powIdentityMembership / adjoinMembership k.1) (IsOpenIsConnectedCondition k) ω) :=
    submoduleZModGt_7 (fun k => adjoinMembership k.1) (fun k => powIdentityMembership / adjoinMembership k.1) (fun k => hmul k.1) IsOpenIsConnectedCondition hGt_23
  have hAdjoinMembershipEqPowDvdPow : ∀ α, Ω α ∣ adjoinMembership α := fun α => by rw [hqA α]; exact pow_dvd_pow _ (Nat.le_add_right _ _)
  obtain ⟨ofApplyExtIffEq, hScMono_2, hScHcard, hScMono⟩ := hOneIdentity_19 w sc' g (ParWidthFactorialBoundTestData.mono (by omega) hScH'Y_6) σ hσ'
    (fun α => (finiteTypeEqSpec α).cardBoundLeRfl (iA α)) hfB (fun α => g.β * Real.exp (iA α * g.η)) hBelowEqBy
    (fun _ => powIdentityMembership) z hScEqBy_10 hLogLeZ_3 hZMembership_3 hBInProof_10 R basisDerivation_2 ε (GenusTailGtCondition.spanUniv_17 w hBInProof_9 logHeightInProof_8) hR1 isOfFinAddOrderInProof_5
    hBasisDerivationEqLeTrans hε0 hSubMemPow Ω hOneBound_33 hScIdentity_9 (fun α => hAevalIdentity_12 α) Ps hScEqLeTrans_4 s valuationSubringInProof_6 hs' hValuationSubringBound_2 hValuationSubringNonneg_2 N
    cardInProof_125 hMulMemO (fun _ => 1) logInProof_152 IsOpenIsConnectedCondition (fun _ _ => (0 : Fin 1)) hPolynomialIdentity_2 ν rfl
    (fun P hP => quantitativeEq _ hP)
  obtain ⟨submoduleSubfield_4, hSubmoduleSubfieldMono, distSubmoduleSubfield, hSubmoduleSubfieldMono_2⟩ := hOneIdentity_19 w scInProof_3 g (ParWidthFactorialBoundTestData.mono (by omega) hH'T_8) σ (hScIdentity_14 ▸ hσ')
    (fun α => g.leRfl (iA α) (tA α)) hfA (fun α => g.β * Real.exp (tA α * g.η)) hLeRflEqBy
    adjoinMembership z hAdjoinMembershipEqBy_3 hLogEqBy_65 (hScIdentity_14 ▸ hZMembership_3) hAInProof_17 R DA ε (GenusTailGtCondition.spanUniv_17 w hAInProof_16 absoluteValueInProof_13) hR1 hH'T
    hLeTransIdentity_116 hε0 hSubMemPow Ω hOneBound_33 (hScIdentity_14 ▸ hScIdentity_9) hScIdentity_12 Ps (hScIdentity_14 ▸ hScEqLeTrans_4) s valuationSubringInProof_6 (hScIdentity_14 ▸ hs') hValuationSubringBound_2 hValuationSubringNonneg_2 N
    (hScIdentity_14 ▸ cardInProof_125) hMulMemO (fun α => powIdentityMembership / adjoinMembership α) hLogEqLogNatCastNonneg
    (fun k => submoduleZMod_67 (adjoinMembership k.1) (IsOpenIsConnectedCondition k)) (fun k => submoduleInProof_254 (adjoinMembership k.1) (powIdentityMembership / adjoinMembership k.1) (IsOpenIsConnectedCondition k)) hSuppLogBound ν rfl
    (fun P hP => by
      rw [quantitativeEq _ hP]
      congr 2
      funext kkImpl
      congr 1
      exact (submoduleZModEqZMod_4 _ _ (hmul kkImpl.1) (hAdjoinMembershipEqPowDvdPow kkImpl.1) (Nat.pos_of_ne_zero (by have := hOneBound_33 kkImpl.1; omega)) (IsOpenIsConnectedCondition kkImpl)).symm)
  have hPowEqPowLePowRight_104 : (g.β * sc.T) ^ cN ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ logInProof_149 hH'T_15
  have hPowIdentity_204 : ∀ b' : ℕ, (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ b' → sc.T ^ cN ≤ (q₀ : ℝ) ^ b' := fun b' h =>
    le_trans (pow_le_pow_left₀ hLtOfLtOfLeIdentity.le (le_mul_of_one_le_left hLtOfLtOfLeIdentity.le hAddBound_15) cN) (le_trans hPowEqPowLePowRight_104 h)
  replace hPowIdentity_204 := hPowIdentity_204 b hb
  have hPowIdentity_319 : ∀ α, sc.Y * (g.β * sc.T) ^ cN ≤ (q₀ : ℝ) ^ n' α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left hPowEqPowLePowRight_104 hY0Impl) (absNormInProof_4 α)
  have hPowIdentity_217 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cN * (sc.n + 1)) ≤ powIdentityMembership :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149 (Nat.mul_le_mul_right _ hH'T_15)) (pow_nonneg hY0Impl _))
      hnAdjoinMembership
  have hMatrixBound_9 := fun α => hName w sc sc₁ g h1 hω hT he hτ hG hlo hY (ParWidthFactorialBoundTestData.mono cardInProof_126 invLeInv) q₀ hq₀ L (finiteTypeEqSpec α) (iA α)
    (tA α) hK expInProof_155 (hIABound α).1 (hIABound α).2.1 (hIABound α).2.2 (hft1Impl α) (hValueEqZero_30 α) (hLe_91 α) (n' α) b k z (hn' α) (hk α)
    hPowIdentity_204 (hPowIdentity_319 α) hLogLeZ_2 hzT (adjoinMembership α) powIdentityMembership (hqA α) coeffInProof_55 hPowIdentity_217 (adjoinMembership_3 α) (JB α)
  choose S hS using hMatrixBound_9
  set r : ℝ≥0 := (⌈sc.T ^ 3⌉₊ : ℝ≥0) with hr
  set submoduleInProof_109 : w.A.M.F := entropyFiltration w.A.toGaussianGeometry (fun ω (k : σ × Fin N) => (IsOpenIsConnectedCondition k ω).val / Ω k.1) with hFV
  set yh : w.A.M.F := boxSum Finset.univ (fun k : σ × Fin N => S k.1 (IsOpenIsConnectedCondition k)) ⊞₂ (2 * r) • submoduleInProof_109 with hyh
  have hCardEqBy_15 : dist ((w.spanUniv_2 (fun k : σ × Fin N => hAInProof_17 k.1) (fun k => submoduleZMod_67 (adjoinMembership k.1) (IsOpenIsConnectedCondition k)) ⊞₂ r • submoduleInProof_109) ⊞₂
      (w.spanUniv_2 (fun k : σ × Fin N => hBInProof_10 k.1) IsOpenIsConnectedCondition ⊞₂ r • submoduleInProof_109)) yh ≤
      (sc.T ^ 3)⁻¹ * Real.sqrt (Fintype.card σ * N) := by
    have key := distLeSqrt_2 w adjoinMembership hdvd Ω (fun α => (adjoinMembership_3 α).Y) (fun α => (JB α).Y) S
      (fun α X hX => ⟨(adjoinMembership_3 α).fix X hX, (adjoinMembership_3 α).mean X hX⟩) (fun α X hX => ⟨(JB α).fix X hX, (JB α).mean X hX⟩)
      (fun α X hX => ⟨(hS α).1.aevalEqU hX, (hS α).2.1 X hX⟩) r (ρ := (sc.T ^ 3)⁻¹)
      (fun α X hX => (hS α).2.2.2.2.2.2 X hX) IsOpenIsConnectedCondition hGt_23
    simp only [PairMemDomUpperData.spanUniv_2, hAInProof_16, hBInProof_9]
    exact key
  rw [hScIdentity_14] at hSubmoduleSubfieldMono distSubmoduleSubfield hSubmoduleSubfieldMono_2
  set δ : ℝ := (sc'.T)⁻¹ with hδ
  set R₁ : ℝ := ((N : ℝ) * R * sc'.T) ^ (mvPolynomialBound + 2) with hR₁
  set B₁ : ℝ := r * (2000 * (Real.sqrt (Fintype.card σ * N * z) + 2)) with hB₁
  have hScIdentity_11 : (1 : ℝ) ≤ N * R * sc'.T :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ hScEqHT) cardInProof_125) hR1) hScEqHT
  have hScEqPowLePowRight : ((N : ℝ) * R * sc'.T) ^ mvPolynomialBound ≤ R₁ := pow_le_pow_right₀ hScIdentity_11 (by omega)
  have hOneLeIffNeZeroIdentity_4 : 1 ≤ R₁ := one_le_pow₀ hScIdentity_11
  have hValuationEqZeroLtIff : 0 < δ := inv_pos.mpr (by linarith)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hScEqHT
  have hLoc : Loc (fun ω (k : σ × Fin N) => (IsOpenIsConnectedCondition k ω).val / Ω k.1) :=
    hGt_23.1.comp (fun v (k : σ × Fin N) => (v k).val / Ω k.1)
  have hSubmoduleEqNormIdentity : submoduleInProof_109.firstMoment = 0 := (w.A.toGaussianGeometry.normIdentity (setoidKer hLoc)).1
  have mvPowerSeriesConstantCoeff_4 : (r • submoduleInProof_109).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hSubmoduleEqNormIdentity, mul_zero]
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hScEqHT) cardInProof_125
  have hK1 : (1 : ℝ) ≤ Fintype.card σ * N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hN1
  have hOneLeMul_2 : (Fintype.card σ : ℝ) * N ≤ sc.T * N := mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg _)
  have hHV := ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory.cardBound_69 IsOpenIsConnectedCondition hGt_23 Ω (hLogLeZ_3 hHahnSeriesDistinct.some)
  have hrR : (r : ℝ) = (⌈sc.T ^ 3⌉₊ : ℝ) := by rw [hr, NNReal.coe_natCast]
  have hr1 : (1 : ℝ) ≤ r := by
    rw [hrR]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos hLtOfLtOfLeIdentity 3)).ne'
  have hr2Impl : (r : ℝ) ≤ 2 * sc.T ^ 3 := by
    rw [hrR]
    linarith only [Nat.ceil_lt_add_one (pow_pos hLtOfLtOfLeIdentity 3).le, one_le_pow₀ (n := 3) coefficientNormInProof]
  have hΦ : w.IsHomogeneousSubalgebraCondition (r • submoduleInProof_109) R₁ B₁ δ :=
    ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory.sqrtInProof_10 w hLoc r hHV hK1 hOneLeMul_2 hz0Impl hzT sc.tEqLeSelfPowLe hN1 hR1 h'T hδ hr1 hr2Impl (by omega)
  have hPowBound_81 : ∀ k : σ × Fin N, IsUniformLocal (IsOpenIsConnectedCondition k) := fun k => (iffCardSubmoduleIndep.mp hGt_23).1 k
  have hH'T_2 : yh.firstMoment = 0 :=
    ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory.spanEqZero_10 _ _ _ (fun k => (hS k.1).2.1 (IsOpenIsConnectedCondition k) (hPowBound_81 k)) hSubmoduleEqNormIdentity
  have h0 := uniformBoundsNonneg w ν (hSubmoduleSubfieldMono.mono hScEqPowLePowRight le_rfl) (hScMono_2.mono hScEqPowLePowRight le_rfl) hOneLeIffNeZeroIdentity_4 hSubmoduleSubfieldMono_2 hScMono
    distSubmoduleSubfield hScHcard mvPowerSeriesConstantCoeff_4 hΦ hCardEqBy_15 hH'T_2 hValuationEqZeroLtIff hδ1
  have hs0 : ∀ α P, 0 ≤ s α P := fun α P => by
    rcases hs α P with h | ⟨h1, -⟩
    · exact h.ge
    · exact le_trans (div_nonneg g.hValuePos.le hLtOfLtOfLeIdentity.le) h1
  have hByIdentity_265 : 41 ≤ c := by
    have h3 : 3 ≤ mvPolynomialBound + 3 := by omega
    have : 1800 ≤ c₀ := by
      rw [hc₀]
      calc 1800 = 200 * 3 * 3 := by norm_num
        _ ≤ 200 * (mvPolynomialBound + 3) * (mvPolynomialBound + 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 200 h3) h3
    omega
  have hPowBound_111 : ∀ α, sc.T ^ 41 ≤ (Ω α : ℝ) := fun α => by
    rw [hFinrankIdentity_8 α]
    calc sc.T ^ 41 ≤ (g.β * sc.T) ^ 41 := pow_le_pow_left₀ hLtOfLtOfLeIdentity.le (le_mul_of_one_le_left hLtOfLtOfLeIdentity.le hAddBound_15) 41
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ logInProof_149 hByIdentity_265
      _ ≤ sc.Y * (g.β * sc.T) ^ c := le_mul_of_one_le_left (by positivity) hHahnSeriesIdentity
      _ ≤ _ := absNormInProof_4 α
  obtain ⟨hprime, hsize⟩ := SqrtLeLeftSqrtNonnegTheory.spanGt_6 w Ω (fun α => dvd_trans (hAdjoinMembershipEqPowDvdPow α) (hdvd α)) hOneBound_33
    sc.tEqLeSelfPowLe hPowBound_111 Ps hPs (hLogLeZ_3 hHahnSeriesDistinct.some) hzT IsOpenIsConnectedCondition hGt_23 S (fun α => (hS α).1) (fun α => (hS α).2.1)
    (fun α => (hS α).2.2.1) (fun α => (hS α).2.2.2.1) (fun α => (hS α).2.2.2.2.1)
    (fun α => (hS α).2.2.2.2.2.1) s valuationSubringInProof_6 hs0 hValuationSubringBound_2 hValuationSubringNonneg_2
  have hCardIdentity_71 : radius yh.shiftByNegFirstMoment ≤ 10 * sc.T ^ 4 * (Fintype.card σ * N) :=
    ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory.spanLePow (fun k : σ × Fin N => S k.1 (IsOpenIsConnectedCondition k)) submoduleInProof_109 r (fun k => (hS k.1).2.2.1 (IsOpenIsConnectedCondition k) (hPowBound_81 k))
      (by rw [hFV, radius_sq_entropyFiltration_eq_entropy hLoc]; exact hHV) (by simp [Fintype.card_prod]) hK1 hz0Impl hzT sc.tEqLeSelfPowLe hr2Impl hH'T_2
  haveI := hHahnSeriesDistinct
  exact SqrtLeLeftSqrtNonnegTheory.logLeBasisDerivation sc.tEqLeSelfPowLe h'T cardInProof_125 (Nat.ceil_lt_add_one (by positivity)).le hR1 hPowBound_112 invLeInv.2.2.2.1
    (hc₀ ▸ hH'T_12) hAddBound_15 (logBound_96 hc1 invLeInv) rfl hScIdentity_14 hσ hz0Impl hzT hε0 hr1 hr2Impl hPs hValuationSubringNonneg_2 h0 hprime
    hCardIdentity_71 (SqrtLeLeftSqrtNonnegTheory.powLeMul_17 sc.tEqLeSelfPowLe) (SqrtLeLeftSqrtNonnegTheory.logLePow_26 coefficientNormInProof hPs) hsize

end ZeroFreeHalfPlane
