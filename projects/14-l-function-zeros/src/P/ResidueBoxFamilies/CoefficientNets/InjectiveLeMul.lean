module
public import P.ResidueBoxFamilies.CoefficientNets.ExistsSubmoduleNeZero
public import P.ResidueBoxFamilies.CoefficientNets.MatrixSubmoduleSubmodule
public import P.ResidueBoxFamilies.CoefficientNets.ExistsStepConditionDist
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.CoefficientNets.SqrtBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem injectiveLeMul_2 : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {ε Θ : ℝ} {κ m k N submoduleInProof_18 q' : ℕ} [NeZero N] [NeZero submoduleInProof_18] [NeZero q']
      {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {matrixInProof_962 : Finset (matrixInProof_2 κ k → ℤ)} {ϖ : ℝ≥0} {R i₀ kl hMap : ℕ} {δ : ℝ},
    ParWidthFactorialBoundTestData c sc g → ResidueFamilyEstimates.TendstoNhdsCondition sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (matrixInProof_47 𝓔 N) →
    (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ k → k < m → Function.Injective (matrixInProof_47 matrixInProof_962 submoduleInProof_18) → matrixInProof_962.Nonempty →
    (∀ x α, |(matrixInProof_47 matrixInProof_962 submoduleInProof_18 x α : ℝ)| ≤ submoduleInProof_18 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) →
    (submoduleInProof_18 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N → (q' : ℝ) * sc.T ^ c ≤ submoduleInProof_18 →
    FamilyOperations.distLeAdd (mulNotMemNonunits (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ResidueFamilyEstimates.oneInProof sc 7) →
    FamilyOperations.CondSuccCondition (MvPolynomialIsHomogeneousCondition (w := w) matrixInProof_962 submoduleInProof_18 ϖ R) (FamilyOperations.distDistBound (5 * k : ℝ≥0) id (mulNotMemNonunits matrixInProof_962 submoduleInProof_18 ϖ R)) (ResidueFamilyEstimates.oneInProof sc 6) → 0 ≤ δ →
    ∀ ζ : ∀ β : matrixInProof_2 κ k, NeZeroFamZModCellData w sc q' (icoIndicator_2 g i₀ kl hMap β), (∀ β, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ β)) →
    Le (zMod_15 (𝓔 := matrixInProof_962) (N₁ := q')) (mulNotMemNonunits (w := w) matrixInProof_962 submoduleInProof_18 ϖ R)
      (FamImpl.smul (5 * k : ℝ≥0) (FamImpl.productSubmodules fun β => (ζ β).toFamImpl)) δ →
    Le (matrixZMod_8 (k := k) 𝓔 N (N₁ := q')) (mulNotMemNonunits (w := w) 𝓔 N ϖ R)
      (FamilyOperations.add (FamImpl.filterLocal ((m - k : ℕ) : ℝ≥0)) (FamImpl.smul ((4 * m + k : ℕ) : ℝ≥0) (FamImpl.productSubmodules fun β => (ζ β).toFamImpl)))
      (C₁ * (δ + (m + 1) * ResidueFamilyEstimates.oneInProof sc 7)) := by
  obtain ⟨Co, honeImpl⟩ := CoefficientNets.existsSubmoduleNeZero
  refine ⟨3 * Co + 108, 12, ?_⟩
  intro C c hC hc w sc g ε Θ κ m k N submoduleInProof_18 q' _ _ _ 𝓔 matrixInProof_962 ϖ R i₀ kl hMap δ invLeInv hByIdentity hε hκ hMBound_6 hLe_51 hΘ realInProof_72 hPowLeT hϖ
    hRpowNonneg hTBound_8 hinj hbdImpl hLogBound_38 hPowIdentity_204 hPowBound_3 hk1Impl injRingHom injectiveMatrix_36 hNeInProof hqInProof_4 integerInProof_15 hq' hmodImpl valuationAlgebraMap_5 hδ ζ hζ hle
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hHkm : (62500 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (62500 : ℝ) ≤ 10 ^ 5) (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hByIdentity.1)
  have hcomapImpl : 1 ≤ C := by omega
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hm1 : 1 ≤ m := by omega
  have hAStrictBound : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast injRingHom.le
  have hCardEqNames : (k : ℝ) ≤ Θ := hkm'.trans hMBound_6
  have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by
    have : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hSubmoduleEqOneLeIffNeZero_2 : (1 : ℝ) ≤ submoduleInProof_18 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne submoduleInProof_18)
  have hHcomapIdentity_2 : (1 : ℝ) ≤ C := by exact_mod_cast hcomapImpl
  have rowInProof_10 : Θ ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) hPowBound_3
  have hPowEqBy_12 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := DivDivEqMulDivOneLeInvTheory.aLePow_15 (by linarith) rowInProof_10
  have hMatrixZModEqZMod : Θ ^ C ≤ sc.T ^ (1 / 1000 : ℝ) :=
    DivDivEqMulDivOneLeInvTheory.aLePow_15 (by positivity) (by rw [← pow_mul, mul_comm]; exact hPowBound_3)
  have hPowEqPowLePowRight_17 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)) rowInProof_10
  have hPowEqPowLePowRight_147 : Θ ^ 3 ≤ Θ ^ C := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
  have hPowEqPowLePowRight_177 : Θ ^ 11 ≤ Θ ^ C := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
  have hLogBound_37 : Real.log sc.T ≤ Θ := by
    have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
    exact (Real.log_le_log hT0Impl (isPreconnectedInProof_12.trans hPowIdentity_204)).trans hLogBound_38
  have hONonneg_2 : 0 < ResidueFamilyEstimates.oneInProof sc 6 := Real.rpow_pos_of_pos hT0Impl _
  have hPrimrecSuccIdentity : ResidueFamilyEstimates.oneInProof sc 6 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hlo : Real.log (ResidueFamilyEstimates.oneInProof sc 6)⁻¹ ≤ Θ := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [Real.log_inv, Real.log_rpow hT0Impl]
    have : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
    linarith
  have hRpowLeRpowOfExponentLeIdentity_4 : ResidueFamilyEstimates.oneInProof sc 6 ≤ ResidueFamilyEstimates.oneInProof sc 7 := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hMonoIdentity_14 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 7 := (Real.rpow_pos_of_pos hT0Impl _).le
  have logInProof_149 : sc.T ^ c ≤ g.β := invLeInv.2.2.2.1
  have hValueNeZero_16 : 0 < (ϖ : ℝ) := by rw [hϖ]; have := g.hValuePos; positivity
  have hLe_57 : 2 / 5 * sc.T ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have he : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.hValuePos_2; positivity)
    have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
    have filterInProof_54 := g.hValuePos
    have : sc.T ≤ g.β * Real.exp (i₀ * g.η) := isPreconnectedInProof_12.trans (logInProof_149.trans (le_mul_of_one_le_right filterInProof_54.le he))
    linarith
  have hPowEqLeDivIff_3 : Θ ^ C ≤ (R : ℝ) / ϖ := by rw [le_div_iff₀ hValueNeZero_16, mul_comm]; exact hRpowNonneg
  have hmarkedImpl : 100 / (ϖ : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
    have h1 : 100 / (ϖ : ℝ) ≤ 250 / sc.T := by rw [div_le_div_iff₀ hValueNeZero_16 hT0Impl]; linarith
    exact h1.trans (DivDivEqMulDivOneLeInvTheory.sqrtAbsLeSqrtLe sc hHkm)
  have hSubmoduleEqBy_18 : (submoduleInProof_18 : ℝ) ≤ N := by
    have hP1 : 1 ≤ (C : ℝ) ^ k := one_le_pow₀ hHcomapIdentity_2
    have hP2 : 1 ≤ ((κ : ℝ) * k) ^ C :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le hOneStrictBound_3 (by exact_mod_cast hk1Impl))
    have hdimLe : 1 ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
    calc (submoduleInProof_18 : ℝ) ≤ submoduleInProof_18 * (C : ℝ) ^ k := le_mul_of_one_le_right (by positivity) hP1
      _ ≤ submoduleInProof_18 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C := le_mul_of_one_le_right (by positivity) hP2
      _ ≤ submoduleInProof_18 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 := le_mul_of_one_le_right (by positivity) hdimLe
      _ ≤ N := integerInProof_15
  have hLogEqLogLeLog_42 : Real.log submoduleInProof_18 ≤ Θ := (Real.log_le_log (by linarith) hSubmoduleEqBy_18).trans hLogBound_38
  obtain ⟨hHcard_3, hHkm_2⟩ := DivDivEqMulDivOneLeInvTheory.oneLeLog_33 (A := (N : ℝ)) (κ := (κ : ℝ)) (j := m) (C := C) hΘ hN1 hLogBound_38
    hcomapImpl realInProof_72 hOneStrictBound_3 hLe_51 hm1 hMBound_6
  obtain ⟨hSubmodule_27, hSubmodule_31⟩ := DivDivEqMulDivOneLeInvTheory.oneLeLog_33 (A := (submoduleInProof_18 : ℝ)) (κ := (κ : ℝ)) (j := k) (C := C) hΘ hSubmoduleEqOneLeIffNeZero_2 hLogEqLogLeLog_42
    hcomapImpl realInProof_72 hOneStrictBound_3 hLe_51 hk1Impl hCardEqNames
  have hMulEqMulLeMulOfNonnegRight_2 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ (by linarith)
  have hEqInProof_53 : Θ * (Θ + 1) = Θ ^ 2 + Θ := by ring
  have realInProof_62 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2 := by
    have := mul_le_mul hLe_51 (by linarith : (m : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    linarith
  have hHkIdentity_3 : (κ : ℝ) * (k + 1) ≤ 2 * Θ ^ 2 := by
    have := mul_le_mul hLe_51 (by linarith : (k : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    linarith
  have algebraMapInProof_149 : ∀ v : SpecAlgebraicClosureCarrier, ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := fun v => by cases v <;> norm_num [padicIntDistinct]
  have hLogEqLogLeLog_5 : Real.log (ResidueFamilyEstimates.oneInProof sc 6)⁻¹ ≤ Θ ^ 2 := hlo.trans (by linarith)
  have hCoeffConditionEqBy : ∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) (R / ϖ) (ResidueFamilyEstimates.oneInProof sc 6) := by
    intro v X hX
    obtain ⟨u, hu, hd⟩ := DivDivEqMulDivOneLeInvTheory.existsStepConditionDist (w := w) hinj hHcard_3 hbdImpl hΘ hm1 hMBound_6 realInProof_62 hHkm_2
      (δ := ResidueFamilyEstimates.oneInProof sc 6 / 4) (by positivity) (by linarith)
      (DivDivEqMulDivOneLeInvTheory.logLePow_67 hONonneg_2 (by norm_num) hlo (by linarith) hΘ) v X hX
    refine ⟨padicIntDistinct v • u, (hu.smul (padicIntDistinct v)).mono ?_, ?_⟩
    · calc ((padicIntDistinct v : ℝ≥0) : ℝ) * Θ ^ 10 ≤ 4 * Θ ^ 10 := mul_le_mul_of_nonneg_right (algebraMapInProof_149 v) (by positivity)
        _ ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := hPowEqPowLePowRight_177
        _ ≤ R / ϖ := hPowEqLeDivIff_3
    · change dist (padicIntDistinct v • u) (padicIntDistinct v • (famInProof (w := w) m v (matrixInProof_47 𝓔 N)).Y X) ≤ ResidueFamilyEstimates.oneInProof sc 6
      rw [RadialMetricAction.distIdentity]
      calc ((padicIntDistinct v : ℝ≥0) : ℝ) * dist u ((famInProof (w := w) m v (matrixInProof_47 𝓔 N)).Y X) ≤ 4 * (ResidueFamilyEstimates.oneInProof sc 6 / 4) :=
            mul_le_mul (algebraMapInProof_149 v) hd dist_nonneg (by norm_num)
        _ = ResidueFamilyEstimates.oneInProof sc 6 := by ring
  have hCoeffConditionEqBy_8 : ∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18))) (R / ϖ) (ResidueFamilyEstimates.oneInProof sc 6) := by
    intro v X hX
    obtain ⟨u, hu, hd⟩ := DivDivEqMulDivOneLeInvTheory.existsStepConditionDist (w := w) injectiveMatrix_36 hSubmodule_27 hqInProof_4 hΘ hk1Impl hCardEqNames hHkIdentity_3 hSubmodule_31
      (δ := ResidueFamilyEstimates.oneInProof sc 6 / 4) (by positivity) (by linarith)
      (DivDivEqMulDivOneLeInvTheory.logLePow_67 hONonneg_2 (by norm_num) hlo (by linarith) hΘ) v X hX
    refine ⟨padicIntDistinct v • u, (hu.smul (padicIntDistinct v)).mono ?_, ?_⟩
    · calc ((padicIntDistinct v : ℝ≥0) : ℝ) * Θ ^ 10 ≤ 4 * Θ ^ 10 := mul_le_mul_of_nonneg_right (algebraMapInProof_149 v) (by positivity)
        _ ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := hPowEqPowLePowRight_177
        _ ≤ R / ϖ := hPowEqLeDivIff_3
    · change dist (padicIntDistinct v • u) (padicIntDistinct v • (famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18)).Y X) ≤ ResidueFamilyEstimates.oneInProof sc 6
      rw [RadialMetricAction.distIdentity]
      calc ((padicIntDistinct v : ℝ≥0) : ℝ) * dist u ((famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18)).Y X) ≤ 4 * (ResidueFamilyEstimates.oneInProof sc 6 / 4) :=
            mul_le_mul (algebraMapInProof_149 v) hd dist_nonneg (by norm_num)
        _ = ResidueFamilyEstimates.oneInProof sc 6 := by ring
  have hρ : ∀ v : SpecAlgebraicClosureCarrier, ((artinLSeries_26 m k v : ℝ≥0) : ℝ) ≤ Θ := by
    intro v
    cases v with
    | none => simp only [artinLSeries_26, NNReal.coe_zero]; linarith
    | some a =>
      simp only [artinLSeries_26, NNReal.coe_natCast]
      exact (Nat.cast_le.mpr (Nat.sub_le m k)).trans hMBound_6
  have hValueNonneg_65 : 0 < ResidueFamilyEstimates.oneInProof sc 6 / (8 * Θ) := by positivity
  have hMulEqBy_4 : ResidueFamilyEstimates.oneInProof sc 6 / (8 * Θ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hLogIdentity_361 : Real.log (ResidueFamilyEstimates.oneInProof sc 6 / (8 * Θ))⁻¹ ≤ Θ ^ 2 :=
    DivDivEqMulDivOneLeInvTheory.logLePow_67 hONonneg_2 (by linarith) hlo (by linarith) hΘ
  have hCardEqBy_81 : ∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (FamilyOperations.distDistBound (artinLSeries_26 m k v) id (famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18))))
      (R / ϖ) (ResidueFamilyEstimates.oneInProof sc 6) := by
    intro v X hX
    obtain ⟨u₁, hu₁, hd₁⟩ := DivDivEqMulDivOneLeInvTheory.existsStepConditionDist (w := w) injectiveMatrix_36 hSubmodule_27 hqInProof_4 hΘ hk1Impl hCardEqNames hHkIdentity_3 hSubmodule_31 hValueNonneg_65 hMulEqBy_4 hLogIdentity_361 v X hX
    obtain ⟨lamSubmodule, hu₂, hd₂⟩ := DivDivEqMulDivOneLeInvTheory.distLeMul_14 (w := w) injectiveMatrix_36 hSubmodule_27 hqInProof_4 hΘ hHkIdentity_3 hSubmodule_31 hValueNonneg_65 hMulEqBy_4 hLogIdentity_361 X hX
    refine ⟨padicIntDistinct v • (u₁ ⊞₂ artinLSeries_26 m k v • lamSubmodule), ((hu₁.box (hu₂.smul (artinLSeries_26 m k v))).smul (padicIntDistinct v)).mono ?_, ?_⟩
    · have hr0 : ((artinLSeries_26 m k v : ℝ≥0) : ℝ) * Θ ^ 8 ≤ Θ * Θ ^ 8 :=
        mul_le_mul_of_nonneg_right (hρ v) (by positivity)
      have intermediateFieldIndepConditionMap : Θ * Θ ^ 8 ≤ Θ ^ 10 := by
        have : Θ ^ 10 = Θ ^ 2 * Θ ^ 8 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc ((padicIntDistinct v : ℝ≥0) : ℝ) * (Θ ^ 10 + ((artinLSeries_26 m k v : ℝ≥0) : ℝ) * Θ ^ 8) ≤ 4 * (Θ ^ 10 + Θ ^ 10) :=
            mul_le_mul (algebraMapInProof_149 v) (by linarith) (by positivity) (by norm_num)
        _ ≤ Θ * Θ ^ 10 := by
            have h10Impl : (0 : ℝ) ≤ Θ ^ 10 := by positivity
            have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ Θ by linarith) h10Impl
            linarith
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := hPowEqPowLePowRight_177
        _ ≤ R / ϖ := hPowEqLeDivIff_3
    · have hDistIdentity_21 : dist lamSubmodule (entropyFiltration w.A.toGaussianGeometry fun o => id (X o)) ≤ ResidueFamilyEstimates.oneInProof sc 6 / (8 * Θ) := hd₂
      change dist (padicIntDistinct v • (u₁ ⊞₂ artinLSeries_26 m k v • lamSubmodule))
        (padicIntDistinct v • ((famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18)).Y X ⊞₂ artinLSeries_26 m k v • entropyFiltration w.A.toGaussianGeometry fun o => id (X o)))
        ≤ ResidueFamilyEstimates.oneInProof sc 6
      rw [RadialMetricAction.distIdentity]
      have hb := RadialMetricAction.distBound u₁ (artinLSeries_26 m k v • lamSubmodule) ((famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18)).Y X)
        (artinLSeries_26 m k v • entropyFiltration w.A.toGaussianGeometry fun o => id (X o))
      rw [RadialMetricAction.distIdentity] at hb
      have hNatDegreeStrictBound_2 : ((artinLSeries_26 m k v : ℝ≥0) : ℝ) * dist lamSubmodule (entropyFiltration w.A.toGaussianGeometry fun o => id (X o)) ≤
          Θ * (ResidueFamilyEstimates.oneInProof sc 6 / (8 * Θ)) := mul_le_mul (hρ v) hDistIdentity_21 dist_nonneg (by linarith)
      have hsum : dist (u₁ ⊞₂ artinLSeries_26 m k v • lamSubmodule)
          ((famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18)).Y X ⊞₂ artinLSeries_26 m k v • entropyFiltration w.A.toGaussianGeometry fun o => id (X o)) ≤
          ResidueFamilyEstimates.oneInProof sc 6 / (8 * Θ) + Θ * (ResidueFamilyEstimates.oneInProof sc 6 / (8 * Θ)) := by linarith
      have e1 : ResidueFamilyEstimates.oneInProof sc 6 / (8 * Θ) + Θ * (ResidueFamilyEstimates.oneInProof sc 6 / (8 * Θ)) = ResidueFamilyEstimates.oneInProof sc 6 * ((1 + Θ) / (8 * Θ)) := by
        field_simp
      have e2 : (1 + Θ) / (8 * Θ) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      calc ((padicIntDistinct v : ℝ≥0) : ℝ) * dist (u₁ ⊞₂ artinLSeries_26 m k v • lamSubmodule)
            ((famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18)).Y X ⊞₂ artinLSeries_26 m k v • entropyFiltration w.A.toGaussianGeometry fun o => id (X o))
          ≤ 4 * (ResidueFamilyEstimates.oneInProof sc 6 * (1 / 4)) := by
            rw [e1] at hsum
            exact mul_le_mul (algebraMapInProof_149 v) (hsum.trans (mul_le_mul_of_nonneg_left e2 hONonneg_2.le)) dist_nonneg (by norm_num)
        _ = ResidueFamilyEstimates.oneInProof sc 6 := by ring
  have hCoeffConditionEqBy_3 : FamilyOperations.CoeffCondition_3 (FamImpl.filterLocal (w := w) (Γ := CoeffEvalCondition matrixInProof_962 submoduleInProof_18) 1) ((⌈(ϖ : ℝ) * Θ ^ 8⌉₊ : ℕ) / ϖ) (ResidueFamilyEstimates.oneInProof sc 6) := by
    intro X hX
    obtain ⟨u, hu, hd⟩ := DivDivEqMulDivOneLeInvTheory.distLeMul_14 (w := w) injectiveMatrix_36 hSubmodule_27 hqInProof_4 hΘ hHkIdentity_3 hSubmodule_31 hONonneg_2 hPrimrecSuccIdentity hLogEqLogLeLog_5 X hX
    refine ⟨(1 : ℝ≥0) • u, (hu.smul 1).mono ?_, ?_⟩
    · rw [NNReal.coe_one, one_mul, le_div_iff₀ hValueNeZero_16, mul_comm]
      exact Nat.le_ceil _
    · change dist ((1 : ℝ≥0) • u) ((1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X) ≤ ResidueFamilyEstimates.oneInProof sc 6
      rw [RadialMetricAction.distIdentity, NNReal.coe_one, one_mul]
      exact hd
  have hGLeLamIdentity : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := hLogBound_38.trans hPowEqBy_12
  have hMulLeOne_3 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
      have e : Θ ^ 3 = Θ * Θ ^ 2 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact realInProof_62.trans (this.trans (hPowEqPowLePowRight_147.trans hMatrixZModEqZMod))
  have hCardEqBy : ∀ v, Le (matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))
      (FamilyOperations.distDistBound (artinLSeries_26 m k v) id (famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18))) (ResidueFamilyEstimates.oneInProof sc 7) := fun v =>
    CoefficientNets.matrixSubmoduleSubmodule_2 (B := (submoduleInProof_18 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) hByIdentity injRingHom hinj injectiveMatrix_36 hqInProof_4 integerInProof_15 hGLeLamIdentity hMulLeOne_3 v
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((κ * (k + 1) * q' : ℕ) : ℝ) / submoduleInProof_18 := ⟨_, rfl⟩
  have hSubmoduleNeMulNeZero : (0 : ℝ) < submoduleInProof_18 := by linarith
  have inlInProof_57 : 0 ≤ τ := by rw [hτ]; positivity
  have hAlgebraMapMemIdentity : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * submoduleInProof_18 := by rw [hτ, div_mul_cancel₀ _ hSubmoduleNeMulNeZero.ne']
  have hPowEqBy_495 : τ ≤ (sc.T ^ 9)⁻¹ := by
    rw [hτ, div_le_iff₀ hSubmoduleNeMulNeZero, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    push_cast
    have hq0Impl : (0 : ℝ) ≤ q' := by positivity
    have hPowEqBy_719 : (κ : ℝ) * (k + 1) ≤ sc.T ^ 2 := by
      have : 2 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hT0Impl.le
      linarith
    have hPowEqLeTrans_45 : sc.T ^ 2 * sc.T ^ 9 ≤ sc.T ^ c := by
      rw [← pow_add]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
    calc (κ : ℝ) * (k + 1) * q' * sc.T ^ 9 = q' * ((κ : ℝ) * (k + 1) * sc.T ^ 9) := by ring
      _ ≤ q' * (sc.T ^ 2 * sc.T ^ 9) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hPowEqBy_719 (by positivity)) hq0Impl
      _ ≤ q' * sc.T ^ c := mul_le_mul_of_nonneg_left hPowEqLeTrans_45 hq0Impl
      _ ≤ submoduleInProof_18 := hq'
  have hτ1 : τ ≤ 1 := hPowEqBy_495.trans (inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof))
  have hNNRealIdentity_11 : 0 < ϖ := NNReal.coe_pos.mp hValueNeZero_16
  have key := honeImpl (w := w) (sc := sc) (g := g) (κ := κ) (m := m) (k := k) (N := N) (submoduleInProof_18 := submoduleInProof_18) (N₁ := q')
    (𝓔 := 𝓔) (matrixInProof_962 := matrixInProof_962) (ϖ := ϖ) (R := R) (R₀ := ⌈(ϖ : ℝ) * Θ ^ 8⌉₊) (i₀ := i₀) (kl := kl) (hMap := hMap)
    (δ := δ) (δ' := ResidueFamilyEstimates.oneInProof sc 7) (o := ResidueFamilyEstimates.oneInProof sc 6) (e := ResidueFamilyEstimates.oneInProof sc 7) (S := Θ ^ C) (τ := τ)
    hByIdentity injRingHom hNNRealIdentity_11 hmarkedImpl hMatrixZModEqZMod hinj injectiveMatrix_36 hNeInProof hCoeffConditionEqBy hCardEqBy_81 hCoeffConditionEqBy_8 hMonoIdentity_14 hδ hMonoIdentity_14 hCardEqBy hmodImpl inlInProof_57 hτ1 hAlgebraMapMemIdentity hCoeffConditionEqBy_3 valuationAlgebraMap_5 ζ hζ hle
  refine FamilyOperations.actInProof key ?_
  have hS2 : Θ ^ C ≤ sc.T ^ 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = sc.T := Real.rpow_one _
    exact hMatrixZModEqZMod.trans (h1.trans (le_self_pow₀ coefficientNormInProof (by norm_num)))
  have realInProof_51 : toFunToLex τ (Θ ^ C) ≤ ResidueFamilyEstimates.oneInProof sc 7 :=
    (ArtinLSeries.BoxShearEstimates.BoxBijectiveTheory.powBoundInProof_416 hTBound_2 inlInProof_57 hPowEqBy_495 (by positivity) hS2).trans
      (DivDivEqMulDivOneLeInvTheory.powBoundInProof_834 sc hTBound_2)
  have hk0Impl : 0 ≤ toFunToLex τ (Θ ^ C) := by unfold toFunToLex; exact Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hAnalyticAtLeMax : (0 : ℝ) ≤ Co := by positivity
  have a1 : ((m : ℝ) + 1) * ResidueFamilyEstimates.oneInProof sc 6 ≤ ((m : ℝ) + 1) * ResidueFamilyEstimates.oneInProof sc 7 :=
    mul_le_mul_of_nonneg_left hRpowLeRpowOfExponentLeIdentity_4 (by positivity)
  have a2 : (Co : ℝ) * (((m : ℝ) + 1) * ResidueFamilyEstimates.oneInProof sc 6) ≤ Co * (((m : ℝ) + 1) * ResidueFamilyEstimates.oneInProof sc 7) :=
    mul_le_mul_of_nonneg_left a1 hAnalyticAtLeMax
  have a3 : 100 * (m : ℝ) * toFunToLex τ (Θ ^ C) ≤ 100 * ((m : ℝ) + 1) * ResidueFamilyEstimates.oneInProof sc 7 := by
    have := mul_le_mul (show 100 * (m : ℝ) ≤ 100 * ((m : ℝ) + 1) by linarith) realInProof_51 hk0Impl (by positivity)
    linarith
  push_cast
  linarith [mul_nonneg hAnalyticAtLeMax hδ, mul_nonneg hAnalyticAtLeMax hMonoIdentity_14, mul_nonneg hm0 hMonoIdentity_14, mul_nonneg (mul_nonneg hAnalyticAtLeMax hm0) hMonoIdentity_14]

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2
