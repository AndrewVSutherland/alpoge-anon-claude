module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.Split
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.RationalPointProperty.Height
public import P.ResidueBoxFamilies.RationalPointProperty.FinitePlaceLeInfinitePlace
public import P.ResidueBoxFamilies.RationalPointProperty.ExistsNeZeroMatrix2
public import P.ResidueBoxFamilies.RationalPointProperty.FamZMod2
public import P.ResidueBoxFamilies.RationalPointProperty.ValueNonneg2
public import P.ResidueBoxFamilies.RationalPointProperty.Mono
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix
public import P.ResidueBoxFamilies.RationalPointProperty.SubringIdentityIdentity
public import P.ResidueBoxFamilies.RationalPointProperty.FamZMod
public import P.ResidueBoxFamilies.RationalPointProperty.LogLeS
public import P.ResidueBoxFamilies.RationalPointProperty.LogLeCard

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BaseRpowNonnegTheory

open ArtinLSeries.Base ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.RampProfiles

open Classical

theorem artinLSeriesBaseGt {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {ι : Type} {a b : ι → ℕ → ℝ → ℝ≥0}
    (e : a = b) {P : (ι → FamImpl w (ZMod q)) → Prop}
    (h : ∀ ζ : ∀ i, NeZeroFamZModCellData w sc q (a i), (∀ i, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ i)) → P fun i => (ζ i).toFamImpl) :
    ∀ ζ : ∀ i, NeZeroFamZModCellData w sc q (b i), (∀ i, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ i)) → P fun i => (ζ i).toFamImpl := by
  subst e; exact h

set_option maxHeartbeats 800000 in
theorem powLeSubring_2 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) (hT : CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce →
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, ∃ C₁ K c : ℕ,
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ U β : ℝ) (n κ kl hMap subringInProof_13 R W q q₁ : ℕ) [NeZero q] [NeZero q₁],
      InjectiveMulVecCondition ce C₁ c B x sc h η ε Θ n κ kl hMap subringInProof_13 R → 0 ≤ x → 0 < β → β ≤ 1 / 20 → η ≤ 1 / 10000 →
      (R : ℝ) ≤ toNNRealInProof_12 h * Θ ^ (C₁ + 1) →
      ((C₁ : ℝ) / ε) ^ n * sc.T ^ c ≤ q₁ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q : ℝ) * sc.T ^ 10 ≤ W →
      (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c ≤ subringInProof_13 →
      (subringInProof_13 : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (NeZeroMatrixToNNRealData w sc h η β n (Fin κ) q q₁ (fun α => matrixInProof_128 η n α.2) ⌊Real.log ε / η⌋
        (C * h * Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log subringInProof_13 + n + Real.log (κ * n)))
        (Θ ^ K) (C * sc.T ^ (-(49 / 50 : ℝ)))
        (Real.sqrt (Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ε⁻¹ + 2)) + (C * n ^ 3 * Real.sqrt (ε * κ) + C * ResidueFamilyEstimates.oneInProof sc 9))
        (3 * sc.n * Real.log sc.Y) U (Θ ^ (-A))
        ((C * n ^ 3 * Real.sqrt (ε * κ) + C * ResidueFamilyEstimates.oneInProof sc 9) / Real.sqrt (Fintype.card (Fin κ × Fin (n + 1))))
        (sc.T ^ (1 / 1000 : ℝ)) 2 0) := by
  have hT0Impl := hT
  obtain ⟨c₀, hQInProof_3⟩ := hT0Impl
  obtain ⟨submoduleGt_4, ValuationMatrixCondition⟩ := heightImpl hH
  obtain ⟨el, DifferentiableAtInlIdentityCondition⟩ := finitePlaceLeInfinitePlace hH hT
  obtain ⟨ev, matrixCardIdentity⟩ := existsNeZeroMatrix hH
  obtain ⟨em, MvPolynomialIsHomogeneousCondition⟩ := cellLeExp hH
  obtain ⟨erImpl, EqvCenCondition⟩ := valueNonneg_226 hH
  refine ⟨c₀ + submoduleGt_4 + el + ev + em + erImpl, fun ce hce => ?_⟩
  obtain ⟨_, TorsionValuationSubringCondition, gam_2, AffineHeightInlIdentityCondition⟩ := hQInProof_3 ce (by omega)
  obtain ⟨HasDerivAtCondition, ValuationMatrixCondition⟩ := ValuationMatrixCondition ce (by omega) TorsionValuationSubringCondition gam_2
  obtain ⟨submonoidEnd_2, comapIffValuation, matrixCardIdentity⟩ := matrixCardIdentity ce (by omega) TorsionValuationSubringCondition gam_2
  obtain ⟨subgroupEquiv_3, cm, MvPolynomialIsHomogeneousCondition⟩ := MvPolynomialIsHomogeneousCondition ce (by omega)
  obtain ⟨addSubgroupInProof_2, cr, EqvCenCondition⟩ := EqvCenCondition ce (by omega)
  obtain ⟨CastCharZeroIntegerData, hCwImpl⟩ : ∃ CastCharZeroIntegerData : ℝ, CastCharZeroIntegerData = 2 * ((HasDerivAtCondition : ℝ) + 1) ^ 2 + 10 * ((TorsionValuationSubringCondition : ℝ) + 1) + 100 := ⟨_, rfl⟩
  refine ⟨CastCharZeroIntegerData, by rw [hCwImpl]; positivity, fun A => ?_⟩
  obtain ⟨submoduleResidueField, cl, DifferentiableAtInlIdentityCondition⟩ := DifferentiableAtInlIdentityCondition ce (by omega) TorsionValuationSubringCondition gam_2 (A + 2)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℕ, C₁ = TorsionValuationSubringCondition + HasDerivAtCondition + submonoidEnd_2 + subgroupEquiv_3 + addSubgroupInProof_2 + submoduleResidueField + 16 := ⟨_, rfl⟩
  obtain ⟨ch, ValuationMatrixCondition⟩ := ValuationMatrixCondition (C₁ + 1)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = C₁ + 1 + HasDerivAtCondition + submonoidEnd_2 + subgroupEquiv_3 + addSubgroupInProof_2 + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 20000 * (K + ⌈A⌉₊ + 10) + c₀ + gam_2 + comapIffValuation + cm + cr + cl + ch := ⟨_, rfl⟩
  refine ⟨C₁, K, c, ?_⟩
  intro B x w sc h η ε Θ U β n κ kl hMap subringInProof_13 R W q q₁ _ _ hS hx hβ hβ' hη hR hq₁ hqqImpl hqW hWDvdN hNLePow_3 hU₁ hU₂
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hS.leTransLe]
  have hn1 : 1 ≤ n := hS.m_pos
  have hLeTransIdentity_3 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hSubMemPow : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hS.ε_pos).mpr (by linarith [hS.cardDepLe])
  have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by
    rw [hS.hPowIdentity]; exact (one_le_pow₀ hSubMemPow).trans (Nat.le_ceil _)
  have hOneBound_61 : (1 : ℝ) ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le hOneStrictBound_3 hLeTransIdentity_3
  have isPreconnectedInProof_12 : sc.T ^ c ≤ h := hS.isDedekindDomainNeIsIntegral.hPowLeH
  have hScEqHT_2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
  have hh1Impl : (1 : ℝ) ≤ h := hScEqHT_2.trans isPreconnectedInProof_12
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hW1Impl : (1 : ℝ) ≤ W := (one_le_mul_of_one_le_of_one_le hq1Impl hExpBound_10).trans hqW
  have hLeMaxRightIdentity_8 : (1 : ℝ) ≤ C₁ := by exact_mod_cast (show 1 ≤ C₁ by omega)
  have hSqrt_27 : ∀ (a y : ℝ) (C' c' : ℕ), 1 ≤ a → 1 ≤ y → C' ≤ C₁ → c' ≤ c →
      a * (C' : ℝ) ^ n * ((κ : ℝ) * n) ^ C' * y ^ c' ≤ a * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * y ^ c := by
    intro a y C' c' ha hy hC hc'
    have ha0 : 0 ≤ a := by linarith
    have hy0 : 0 ≤ y := by linarith
    have h1 : (C' : ℝ) ^ n ≤ (C₁ : ℝ) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hC) n
    have h2 : ((κ : ℝ) * n) ^ C' ≤ ((κ : ℝ) * n) ^ C₁ := pow_le_pow_right₀ hOneBound_61 hC
    have h3 : y ^ c' ≤ y ^ c := pow_le_pow_right₀ hy hc'
    apply mul_le_mul _ h3 (pow_nonneg hy0 _) (mul_nonneg (mul_nonneg ha0 (by positivity)) (by positivity))
    apply mul_le_mul _ h2 (by positivity) (mul_nonneg ha0 (by positivity))
    exact mul_le_mul_of_nonneg_left h1 ha0
  have hSubringEqLeTrans_3 : (1 : ℝ) ≤ subringInProof_13 := le_trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hW1Impl (one_le_pow₀ hLeMaxRightIdentity_8)) (one_le_pow₀ hOneBound_61)) hScEqHT_2) hWDvdN
  have : NeZero W := ⟨by exact_mod_cast (show (W : ℝ) ≠ 0 by linarith)⟩
  have : NeZero subringInProof_13 := ⟨by exact_mod_cast (show (subringInProof_13 : ℝ) ≠ 0 by linarith)⟩
  have oneLeExpExp : ∀ k p : ℕ, 0 < k → k * p ≤ c → Θ ^ p ≤ sc.T ^ ((k : ℝ)⁻¹) :=
    fun k p hk hp => RpowSubLogLeRpowDivTheory.powBoundInProof_304 hOneStrictBound_2 hS.hPowBound_11 hk hp
  have hPowEqLeTrans_2 : ∀ p : ℕ, 1000 * p ≤ c → Θ ^ p ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro p hp
    have := oneLeExpExp 1000 p (by norm_num) hp
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) by norm_num] at this
  have hPowEqPowLePowRight_4 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hPowIdentity_748 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hPowEqRpowLeRpowOfExponentLe_2 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have differentiableOnEqExp : 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / 20 := RpowSubLogLeRpowDivTheory.logLePow_47 hLtOfLtOfLeIdentity
    ((pow_le_pow_left₀ (by norm_num) hS.leTransLe 10).trans (oneLeExpExp 2000 10 (by norm_num) (by omega)))
  have hUnfoldIdentity_2 : ∀ i, 0 ≤ ResidueFamilyEstimates.oneInProof sc i := fun i => by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have hByIdentity_428 : ∀ i j : ℕ, i ≤ j → ResidueFamilyEstimates.oneInProof sc i ≤ ResidueFamilyEstimates.oneInProof sc j := by
    intro i j hij
    unfold ResidueFamilyEstimates.oneInProof
    apply Real.rpow_le_rpow_of_exponent_le coefficientNormInProof
    have : ((1 : ℝ) / 3) ^ j ≤ (1 / 3) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    linarith
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hRpowNonnegIdentity_2 : ResidueFamilyEstimates.oneInProof sc 9 ≤ Θ ^ (-A) / 100 := by
    unfold ResidueFamilyEstimates.oneInProof; exact RpowSubLogLeRpowDivTheory.powBoundInProof_651 hLtOfLtOfLeIdentity hS.leTransLe (oneLeExpExp 19683 _ (by norm_num) (by omega))
  have hS0 := hS.mono hx (show 0 ≤ C₁ by omega) (show c₀ ≤ c by omega)
  have hST := hS.mono hx (show TorsionValuationSubringCondition ≤ C₁ by omega) (show gam_2 ≤ c by omega)
  have depInProof_133 := hS.mono hx (show HasDerivAtCondition ≤ C₁ by omega) (show ch ≤ c by omega)
  have toBlocksInProof_2 := hS.mono hx (show submoduleResidueField ≤ C₁ by omega) (show cl ≤ c by omega)
  have hCNeAdd := hS.mono hx (show submonoidEnd_2 ≤ C₁ by omega) (show comapIffValuation ≤ c by omega)
  have hValuationIdentity_2 := hS.mono hx (show subgroupEquiv_3 ≤ C₁ by omega) (show cm ≤ c by omega)
  have hMatrixZModEqZMod := hS.mono hx (show addSubgroupInProof_2 ≤ C₁ by omega) (show cr ≤ c by omega)
  have invLeInv : ParWidthFactorialBoundTestData c₀ sc hS.normLePow := by
    refine ⟨⟨?_, hS.hExistsCongrBound_2⟩, hS0.wide⟩
    rw [hS.isDedekindDomainNeIsIntegral.fderivEqElim]
    exact inv_anti₀ (pow_pos hLtOfLtOfLeIdentity _) (pow_le_pow_right₀ coefficientNormInProof (by omega))
  have hϖ : ((toNNRealInProof_12 h : ℝ≥0) : ℝ) = 2 / 5 * h := by
    unfold toNNRealInProof_12; exact Real.coe_toNNReal _ (by linarith)
  have hRT : (R : ℝ) ≤ toNNRealInProof_12 h * sc.T := by
    refine hR.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hS.hPowBound_11
  obtain ⟨𝓔, hNeInProof, hinj, hbdImpl, hWideSubfieldIdentity⟩ := AffineHeightInlIdentityCondition w sc hS.normLePow invLeInv hST.wide hST.hExistsCongrBound hST.isDedekindDomainNeIsIntegral.hPowBound_15 hS.isDedekindDomainNeIsIntegral.fderivEqElim hS.subfieldIdentity_2
    ε Θ n κ hS.ε_pos hS.cardDepLe (by show η ≤ 1 / 10; linarith [hS.existsCongr]) hS.hPowIdentity hn1 hS.natAbsLeSubgroup hS.realInProof_9 hS.realInProof_13 hS.hLe_39
    hS.hLogBound_18 hS.leTransLe hST.realInProof_20 hST.hPowBound_11 (toNNRealInProof_12 h) kl kl hMap le_rfl (le_of_eq rfl)
    (by
      rw [hϖ]; simp only [InjectiveMulVecCondition.normLePow, expMulPos]
      rw [mul_assoc h, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
    hS.hLogIdentity hS.finCasesEq subringInProof_13 hST.posCardLe hS.expBound_3
  obtain ⟨-, hEquivFinIdentity_5, hSqrt_43, -⟩ := hWideSubfieldIdentity R hST.hMulBound_2 hRT
  have hIsRatIdentity := ValuationMatrixCondition B x w sc h η ε Θ n κ kl hMap subringInProof_13 R depInProof_133 𝓔 ⟨hNeInProof, hinj, hbdImpl⟩ hR
  have realInProof_72 : ∀ C' : ℕ, C' ≤ C₁ → (C' : ℝ) ≤ Θ := fun C' h' => le_trans (by exact_mod_cast h') hS.realInProof_20
  have hNBound_8 : (n : ℝ) ≤ Θ := hS.realInProof_9
  have hLe_51 : (κ : ℝ) ≤ Θ := hS.realInProof_13
  have hLogBound_38 : Real.log (subringInProof_13 : ℝ) ≤ Θ := hS.expBound_3
  have hLogEqLogNonneg_80 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg hOneBound_61
  have hLogEqLogNonneg_10 : 0 ≤ Real.log (subringInProof_13 : ℝ) := Real.log_nonneg hSubringEqLeTrans_3
  have hValuationEqBy_25 : (toNNRealInProof_12 h : ℝ) ≤ h := by rw [hϖ]; linarith
  have realInProof_162 : (HasDerivAtCondition : ℝ) ≤ Θ := realInProof_72 HasDerivAtCondition (by omega)
  obtain ⟨hClosedBallMembership, hX⟩ := RpowSubLogLeRpowDivTheory.logNonneg_51 (HasDerivAtCondition := HasDerivAtCondition) hS.leTransLe realInProof_162 hNBound_8 hLe_51 hOneBound_61 hSubringEqLeTrans_3 hLogBound_38 (by positivity) hValuationEqBy_25
    ((pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hS.hPowBound_11)
  have hLogIdentity_69 : 0 ≤ (HasDerivAtCondition : ℝ) * toNNRealInProof_12 h * n ^ 2 * (κ * (n + 1) * (Real.log subringInProof_13 + HasDerivAtCondition * n + HasDerivAtCondition * Real.log (κ * n))) + sc.T ^ ch :=
    add_nonneg hClosedBallMembership (pow_nonneg hLtOfLtOfLeIdentity.le _)
  have hMulEqBy_100 : (5 * (n : ℝ))⁻¹ ≤ 1 / 5 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hMulIdentity_270 : (0 : ℝ) ≤ (5 * (n : ℝ))⁻¹ := by positivity
  have hDv := mul_le_mul_of_nonneg_right hMulEqBy_100 hLogIdentity_69
  have hCastNeZeroDistinct_8 := mul_nonneg hMulIdentity_270 hLogIdentity_69
  have hTs : ∀ c' : ℕ, c' + 1 ≤ c → sc.T ^ c' * 100 ≤ h := by
    intro c' hc'
    have h1 : sc.T ^ (c' + 1) ≤ h := (pow_le_pow_right₀ coefficientNormInProof hc').trans isPreconnectedInProof_12
    rw [pow_succ] at h1
    have := mul_le_mul_of_nonneg_left sc.tEqLeSelfPowLe (pow_nonneg hLtOfLtOfLeIdentity.le c')
    linarith
  have hhT : 100 * h ≤ h * sc.T := by
    have := mul_le_mul_of_nonneg_left sc.tEqLeSelfPowLe (show (0 : ℝ) ≤ h by linarith)
    linarith
  have hLeTransIdentity_52 : ∀ a : ℕ, a + 1 ≤ K → Θ ^ a * 100 ≤ Θ ^ K := by
    intro a ha
    calc Θ ^ a * 100 ≤ Θ ^ a * Θ := mul_le_mul_of_nonneg_left hS.leTransLe (pow_nonneg hFrameIdentity_4.le _)
      _ = Θ ^ (a + 1) := (pow_succ _ _).symm
      _ ≤ Θ ^ K := pow_le_pow_right₀ hOneStrictBound_2 ha
  have hPowBound_100 : Θ ^ K ≤ sc.T ^ (1 / 1000 : ℝ) := hPowEqLeTrans_2 K (by omega)
  have hPowEqPowZero : 100 ≤ Θ ^ K := by have := hLeTransIdentity_52 0 (by omega); rw [pow_zero, one_mul] at this; exact this
  have ht0Impl : (0 : ℝ) ≤ sc.T ^ (-(49 / 50 : ℝ)) := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have ht1Impl : sc.T ^ (-(49 / 50 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hTBound_3 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := hPowEqLeTrans_2 2 (by omega)
  have hPowEqLeTrans : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := hPowEqLeTrans_2 3 (by omega)
  have hPowIdentity_905 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith only [hS.leTransLe]
  have hPowEqPowLePowRight_15 : 5 * (100 * (n : ℝ) + 2) + 100 ≤ Θ ^ 3 := by
    have : Θ * 10000 ≤ Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_left hPowIdentity_905 hFrameIdentity_4.le
      have e : Θ * Θ ^ 2 = Θ ^ 3 := by ring
      linarith
    linarith
  have hCoeffNePowNeZero : 0 ≤ (TorsionValuationSubringCondition : ℝ) * n ^ 3 * Real.sqrt (ε * κ) := by positivity
  have hMonoIdentity_14 := hByIdentity_428 7 9 (by norm_num)
  have hE2Impl := hByIdentity_428 2 9 (by norm_num)
  have hUnfoldIdentity_13 := hUnfoldIdentity_2 7
  have hUnfoldIdentity_19 := hUnfoldIdentity_2 9
  have hValueNonneg : (0 : ℝ) ≤ Θ ^ (-(A + 2)) := Real.rpow_nonneg hFrameIdentity_4.le _
  have hMapInjectiveDistinct : (0 : ℝ) ≤ Θ ^ (C₁ + 1 + HasDerivAtCondition) := pow_nonneg hFrameIdentity_4.le _
  have hv0Impl : (0 : ℝ) ≤ Θ ^ submonoidEnd_2 := pow_nonneg hFrameIdentity_4.le _
  have hm0 : (0 : ℝ) ≤ Θ ^ subgroupEquiv_3 := pow_nonneg hFrameIdentity_4.le _
  have hr0 : (0 : ℝ) ≤ Θ ^ addSubgroupInProof_2 := pow_nonneg hFrameIdentity_4.le _
  have hPowEqPowNonneg_13 : (0 : ℝ) ≤ sc.T ^ comapIffValuation := pow_nonneg hLtOfLtOfLeIdentity.le _
  have hFilterEqFrame : (0 : ℝ) ≤ sc.T ^ cm := pow_nonneg hLtOfLtOfLeIdentity.le _
  have hPowEqPowNonneg_23 : (0 : ℝ) ≤ sc.T ^ cr := pow_nonneg hLtOfLtOfLeIdentity.le _
  have hTvImpl := hTs comapIffValuation (by omega)
  have hTm := hTs cm (by omega)
  have hTr := hTs cr (by omega)
  have intermediateFieldInProof_131 := hTs ch (by omega)
  have hSubmonoidEndEqMulNonneg : (0 : ℝ) ≤ submonoidEnd_2 * Θ ^ (-(A + 2)) := mul_nonneg (Nat.cast_nonneg _) hValueNonneg
  have hValueEqZero_16 := hLeTransIdentity_52 (C₁ + 1 + HasDerivAtCondition) (by omega)
  have hSubmonoidEndIdentity := hLeTransIdentity_52 submonoidEnd_2 (by omega)
  have isLtInProof_6 := hLeTransIdentity_52 subgroupEquiv_3 (by omega)
  have sqrtCard_3 := hLeTransIdentity_52 addSubgroupInProof_2 (by omega)
  have hLogCard_3 : Real.log 𝓔.card + (Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * Real.log subringInProof_13
      ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine (FloorNonnegNegLeTheory.logLeCard_5 𝓔 hNeInProof hinj (by positivity) hbdImpl).trans ?_
    have hcard : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = κ * (n + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have hAddIdentity_201 : ((TorsionValuationSubringCondition + 1 : ℕ) : ℝ) ≤ Θ := realInProof_72 (TorsionValuationSubringCondition + 1) (by omega)
    push_cast at hAddIdentity_201
    exact RpowSubLogLeRpowDivTheory.logLeS_5 hS.leTransLe hAddIdentity_201 hNBound_8 hLe_51 hLeTransIdentity_3 hOneStrictBound_3 hSubringEqLeTrans_3 hLogBound_38 (hPowEqLeTrans_2 6 (by omega))
  obtain ⟨hSubring_17, existsMatrixFinrank, spanEqTop_3, existsTotalDegree⟩ := matrixCardIdentity B x w sc h η ε Θ n κ kl hMap subringInProof_13 R hCNeAdd 𝓔 ⟨hNeInProof, hinj, hbdImpl⟩
    (U + 30 * Real.log sc.T) (Θ ^ (-(A + 2))) _ (sc.T ^ (1 / 1000 : ℝ)) _ _ _ _ _
    (le_trans (hSqrt_27 _ _ _ _ hSubringEqLeTrans_3 hMulEqOneLeMulOfOneLeOfOneLe (by omega) (by omega)) hNLePow_3)
    (by linarith [hPowEqPowLePowRight_4]) (by linarith) le_rfl hLogCard_3 (by positivity) (by linarith)
    hLogIdentity_69 (by linarith) (one_le_pow₀ hOneStrictBound_2) (by linarith) hValueNonneg (by linarith) hUnfoldIdentity_13 ht0Impl
    (by
      intro Q _ hQ hQ1Impl hQ2Impl hPowBound_80 J
      obtain ⟨k, rfl⟩ := hQ
      have hk2Impl : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by push_cast; exact Real.log_pow 2 k
      refine DifferentiableAtInlIdentityCondition B x w sc h η ε Θ n κ kl hMap subringInProof_13 R toBlocksInProof_2 𝓔 ⟨hNeInProof, hinj, hbdImpl⟩ k ?_ (by rw [← hk2Impl]; exact hQ2Impl)
        (by rw [← hk2Impl]; linarith) J
      have h3 : Real.exp (3 * sc.n * Real.log sc.Y) ≤ (2 : ℝ) ^ k := by
        rw [← Real.exp_log (show (0 : ℝ) < 2 ^ k by positivity), Real.log_pow]
        exact Real.exp_le_exp.mpr (by rw [← hk2Impl]; exact hQ2Impl)
      exact le_trans (le_trans (hSqrt_27 _ _ _ _ hSubringEqLeTrans_3 hMulEqOneLeMulOfOneLeOfOneLe (by omega) (by omega)) hNLePow_3) h3)
    hSqrt_43 (hXUnfold hEquivFinIdentity_5 (by positivity) (hPowEqLeTrans_2 TorsionValuationSubringCondition (by omega))) hIsRatIdentity
  have hByIdentity_91 : (q₁ : ℝ) ≤ W := by
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ q₁ by positivity) hExpBound_10
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ q by positivity) hExpBound_10
    linarith
  have hPowEqBy_429 : ∀ (a : ℝ) (c' : ℕ), 0 ≤ a → a ≤ C₁ → c' ≤ c → (a / ε) ^ n * sc.T ^ c' ≤ q₁ := by
    intro a c' ha matrixIdentity_56 hc'
    refine le_trans ?_ hq₁
    apply mul_le_mul _ (pow_le_pow_right₀ coefficientNormInProof hc') (pow_nonneg hLtOfLtOfLeIdentity.le _) (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hS.ε_pos.le) _)
    exact pow_le_pow_left₀ (div_nonneg ha hS.ε_pos.le) (div_le_div_of_nonneg_right matrixIdentity_56 hS.ε_pos.le) n
  have hLeTransIdentity_40 : (W : ℝ) * (TorsionValuationSubringCondition : ℝ) ^ n * ((κ : ℝ) * n) ^ TorsionValuationSubringCondition * sc.T ^ gam_2 ≤ subringInProof_13 :=
    le_trans (hSqrt_27 _ _ _ _ hW1Impl coefficientNormInProof (by omega) (by omega)) hWDvdN
  have smoothCurve_4 : ((TorsionValuationSubringCondition : ℝ) / ε) ^ n * sc.T ^ gam_2 ≤ W :=
    (hPowEqBy_429 _ _ (Nat.cast_nonneg _) (by exact_mod_cast (show TorsionValuationSubringCondition ≤ C₁ by omega)) (by omega)).trans hByIdentity_91
  have hExistsCongrIdentity := artinLSeriesBaseGt (q := W) (funext fun α => icoIndicatorEqMatrix hCNeAdd.hh hCNeAdd.hη hCNeAdd.existsCongr kl hMap α)
    (P := fun f => Le zMod_2 (famMatrix (w := w) 𝓔 subringInProof_13 (toNNRealInProof_12 h) R) (FamImpl.productSubmodules f)
      ((TorsionValuationSubringCondition : ℝ) * n ^ 3 * Real.sqrt (ε * κ) + ResidueFamilyEstimates.oneInProof sc 7 + ResidueFamilyEstimates.oneInProof sc 9))
    (existsMatrixFinrank W hLeTransIdentity_40 smoothCurve_4)
  have hSubringEqBy_7 : (W : ℝ) * sc.T ^ 10 ≤ subringInProof_13 := by
    refine le_trans ?_ hWDvdN
    have a1 : (1 : ℝ) ≤ (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLeMaxRightIdentity_8) (one_le_pow₀ hOneBound_61)
    have a3 : sc.T ^ 10 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
    calc (W : ℝ) * sc.T ^ 10 ≤ (W * ((C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁)) * sc.T ^ c :=
          mul_le_mul (le_mul_of_one_le_right (by linarith) a1) a3 (by positivity) (by positivity)
      _ = _ := by ring
  have expInProof_148 : (16 : ℝ) ≤ C₁ := by exact_mod_cast (show 16 ≤ C₁ by omega)
  obtain ⟨mulBoundInProof_85, uniformBounds_51, hMulBoundUniformBounds, valuationBound_25⟩ := MvPolynomialIsHomogeneousCondition B x w sc h η ε Θ n κ kl hMap subringInProof_13 R hValuationIdentity_2 W
    hSubringEqBy_7 ((hPowEqBy_429 16 cm (by norm_num) expInProof_148 (by omega)).trans hByIdentity_91) (famMatrix (w := w) 𝓔 subringInProof_13 (toNNRealInProof_12 h) R) _ _ _ _ _ _ _ _ _
    (by linarith [one_le_pow₀ (n := C₁ + 1 + HasDerivAtCondition) hOneStrictBound_2]) (by linarith)
    (add_nonneg (mul_nonneg hMulIdentity_270 hLogIdentity_69) hPowEqPowNonneg_13) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by positivity) (by linarith) le_rfl (by linarith) (by linarith) existsTotalDegree spanEqTop_3 hSubring_17 hExistsCongrIdentity
  obtain ⟨I, -⟩ := EqvCenCondition B x w sc h η ε Θ n κ kl hMap subringInProof_13 R hMatrixZModEqZMod β hβ' W q q₁ hSubringEqBy_7 hqW hqqImpl
    (hPowEqBy_429 16 cr (by norm_num) expInProof_148 (by omega))
    (famZMod_23 W (famMatrix (w := w) 𝓔 subringInProof_13 (toNNRealInProof_12 h) R)) _ _ _ _ _ _ _ _
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by positivity) (by linarith) (by linarith) (by linarith) mulBoundInProof_85 uniformBounds_51 hMulBoundUniformBounds valuationBound_25
  have hk₀ : (⌊Real.log ε / η⌋ : ℤ) = -(kl : ℤ) := by
    have ha : 0 ≤ Real.log ε⁻¹ / η := div_nonneg (Real.log_nonneg hSubMemPow) hS.hη.le
    rw [hS.finCasesEq, show Real.log ε / η = -(Real.log ε⁻¹ / η) by rw [Real.log_inv]; ring, Int.floor_neg]
    congr 1
    exact (Int.natCast_ceil_eq_ceil ha).symm
  rw [hk₀]
  have hByIdentity_652 : 100 ≤ CastCharZeroIntegerData := by
    rw [hCwImpl]; linarith [sq_nonneg ((HasDerivAtCondition : ℝ) + 1), (Nat.cast_nonneg TorsionValuationSubringCondition : (0 : ℝ) ≤ TorsionValuationSubringCondition)]
  have hSqrtEqBy_29 : 5 * ((TorsionValuationSubringCondition : ℝ) * n ^ 3 * Real.sqrt (ε * κ)) ≤ CastCharZeroIntegerData * n ^ 3 * Real.sqrt (ε * κ) := by
    have h1 : 5 * (TorsionValuationSubringCondition : ℝ) ≤ CastCharZeroIntegerData := by
      rw [hCwImpl]; linarith [sq_nonneg ((HasDerivAtCondition : ℝ) + 1), (Nat.cast_nonneg TorsionValuationSubringCondition : (0 : ℝ) ≤ TorsionValuationSubringCondition)]
    have h2 : (0 : ℝ) ≤ n ^ 3 * Real.sqrt (ε * κ) := by positivity
    linarith [mul_le_mul_of_nonneg_right h1 h2]
  have h32 : 32 * ResidueFamilyEstimates.oneInProof sc 9 ≤ CastCharZeroIntegerData * ResidueFamilyEstimates.oneInProof sc 9 := mul_le_mul_of_nonneg_right (by linarith) hUnfoldIdentity_19
  have hA2 : (submonoidEnd_2 : ℝ) * Θ ^ (-(A + 2)) ≤ Θ ^ (-A) / 100 := RpowSubLogLeRpowDivTheory.powBoundInProof_420 hS.leTransLe (realInProof_72 submonoidEnd_2 (by omega))
  have hPowEqRpowNonneg_10 : (0 : ℝ) ≤ Θ ^ (-A) := Real.rpow_nonneg hFrameIdentity_4.le _
  refine ⟨(NeZeroMatrixToNNRealData.mono I ?_ ?_ ?_ ?_ le_rfl ?_ ?_ ?_ le_rfl le_rfl).choose⟩
  ·
    have hcard : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = κ * (n + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have hAddEqBy_166 : (HasDerivAtCondition : ℝ) * (HasDerivAtCondition + 1) + 1 ≤ CastCharZeroIntegerData := by
      rw [hCwImpl]; nlinarith only [Nat.cast_nonneg (α := ℝ) HasDerivAtCondition, Nat.cast_nonneg (α := ℝ) TorsionValuationSubringCondition]
    exact RpowSubLogLeRpowDivTheory.logBound_411 hLeTransIdentity_3 hOneStrictBound_3 hSubringEqLeTrans_3 hh1Impl hValuationEqBy_25 (pow_nonneg hLtOfLtOfLeIdentity.le _) intermediateFieldInProof_131 hPowEqPowNonneg_13 hTvImpl hFilterEqFrame hTm hPowEqPowNonneg_23 hTr hAddEqBy_166
  ·
    linarith
  ·
    linarith [mul_le_mul_of_nonneg_right (show (12 : ℝ) ≤ CastCharZeroIntegerData by linarith) ht0Impl]
  ·
    have hsq : Real.sqrt ((Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * (n * (Real.log ε⁻¹ + 2)))
        = Real.sqrt ((Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * n * (Real.log ε⁻¹ + 2)) := by rw [mul_assoc]
    linarith
  ·
    linarith
  ·
    linarith
  ·
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    linarith

end ArtinLSeries.Base.BaseRpowNonnegTheory
