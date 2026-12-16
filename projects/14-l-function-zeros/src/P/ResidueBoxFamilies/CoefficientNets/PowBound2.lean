module
public import P.ResidueBoxFamilies.CoefficientNets.ExistsSubmoduleNeZero
public import P.ResidueBoxFamilies.CoefficientNets.MatrixSubmoduleSubmodule
public import P.ResidueBoxFamilies.CoefficientNets.CoeffConditionFam2
public import P.ResidueBoxFamilies.CoefficientNets.CoeffConditionFam3
public import P.ResidueBoxFamilies.CoefficientNets.MatrixSubmodule
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

namespace OneLeIffNeZeroNeZeroTheory

theorem powBoundInProof_1839 {T τ S : ℝ} (hT : 100 ≤ T) (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ 2 / T) (hS : S ≤ T ^ (1 / 1000 : ℝ)) :
    toFunToLex τ S ≤ 2 * T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have hT0Impl : 0 ≤ T := by linarith
  have hLtOfLtOfLeIdentity : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hsq : √T * √T = T := Real.mul_self_sqrt hT0Impl
  have hs2Impl : 2 ≤ √T := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hSqrtPosIdentity : 0 < √T := by linarith
  have hPowEqLeTrans_3 : 2 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hT0Impl, ← Real.sqrt_eq_rpow, div_le_iff₀ hLtOfLtOfLeIdentity]
    calc (2 : ℝ) ≤ √T := hs2Impl
      _ = (√T)⁻¹ * T := by rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hSqrtPosIdentity.ne', hsq]
  have hLogCard_2 : τ ≤ T ^ (-(1 / 2 : ℝ)) := hτ.trans hPowEqLeTrans_3
  have hA : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-(1 / 2 : ℝ))) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow inlInProof_57 hLogCard_2 (by norm_num)
      _ = T ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_mul hT0Impl]; norm_num
  have hB : τ * S ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ * S ≤ τ * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hS inlInProof_57
      _ ≤ T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hLogCard_2 (Real.rpow_nonneg hT0Impl _)
      _ = T ^ (-(1 / 2 : ℝ) + 1 / 1000) := (Real.rpow_add hLtOfLtOfLeIdentity _ _).symm
      _ ≤ T ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hpowImpl : (T ^ (-(3 / 16 : ℝ))) ^ 2 = T ^ (-(3 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]; norm_num
  have hk : toFunToLex τ S ≤ 2 * T ^ (-(3 / 16 : ℝ)) := by
    unfold toFunToLex
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((2 * T ^ (-(3 / 16 : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, hpowImpl]; linarith)
      _ = 2 * T ^ (-(3 / 16 : ℝ)) := Real.sqrt_sq (mul_nonneg (by norm_num) (Real.rpow_nonneg hT0Impl _))
  exact hk.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)) (by norm_num))

theorem valuePos_257 (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) {ϖ : ℝ} (i₀ : ℕ) (hT : 2500 ≤ sc.T)
    (hϖ : ϖ = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (hArithmeticActionMemSubmodule : g.β⁻¹ ≤ sc.τ) :
    0 < ϖ ∧ 1000 / ϖ ≤ ResidueFamilyEstimates.oneInProof sc 7 := by
  have hT0Impl : 0 ≤ sc.T := by linarith
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hβ := g.hValuePos
  have hex : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
  have valuationAlgebraMap_7 : 2 / 5 * g.β ≤ ϖ := by
    rw [hϖ]
    have := mul_le_mul_of_nonneg_left hex hβ.le
    linarith
  have hNNRealIdentity_2 : 0 < ϖ := lt_of_lt_of_le (by positivity) valuationAlgebraMap_7
  refine ⟨hNNRealIdentity_2, ?_⟩
  have h1 : 1000 / ϖ ≤ 2500 * g.β⁻¹ := by
    calc 1000 / ϖ ≤ 1000 / (2 / 5 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) valuationAlgebraMap_7
      _ = 2500 * g.β⁻¹ := by field_simp; ring
  have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right sc.addLeLog hT0Impl
  have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 :=
    pow_le_pow_left₀ (div_nonneg sc.valuePos.le hT0Impl) h2 4
  have h4 : 2500 * (1 / sc.T / sc.T) ^ 4 ≤ (sc.T ^ 7)⁻¹ := by
    have h7 : 0 < sc.T ^ 7 := pow_pos hLtOfLtOfLeIdentity 7
    rw [show (1 / sc.T / sc.T) ^ 4 = 1 / (sc.T * sc.T ^ 7) by field_simp]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h7]
    linarith [mul_le_mul_of_nonneg_right hT h7.le]
  have h5 : (sc.T ^ 7)⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 7 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [show (sc.T ^ 7)⁻¹ = sc.T ^ (-(7 : ℝ)) by
      rw [Real.rpow_neg hT0Impl, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have h6Impl := sc.hPowBound_2
  linarith

theorem powBoundInProof_228 {Θ T : ℝ} {C j : ℕ} (hΘ : 1 ≤ Θ) (hPowBound_3 : Θ ^ (1000 * C) ≤ T) (hj : j ≤ C) :
    Θ ^ j ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : 0 ≤ Θ ^ j := by positivity
  have h1 : (Θ ^ j) ^ 1000 ≤ T := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hΘ (by omega)).trans hPowBound_3
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((1000 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast h0 (by norm_num)] at h2
  convert h2 using 2
  norm_num

end OneLeIffNeZeroNeZeroTheory

open OneLeIffNeZeroNeZeroTheory in
theorem powBoundInProof_778 : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {ε Θ : ℝ} {κ m N q' : ℕ} [NeZero N] [NeZero q']
      {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {ϖ : ℝ≥0} {R i₀ kl hMap : ℕ},
    ParWidthFactorialBoundTestData c sc g → ResidueFamilyEstimates.TendstoNhdsCondition sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (matrixInProof_47 𝓔 N) →
    (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ m → (q' : ℝ) * sc.T ^ c ≤ N →
    FamilyOperations.distLeAdd (mulNotMemNonunits (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ResidueFamilyEstimates.oneInProof sc 7) →
    ∀ ζ : ∀ β : matrixInProof_2 κ 0, NeZeroFamZModCellData w sc q' (icoIndicator_2 g i₀ kl hMap β), (∀ β, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ β)) →
    Le (matrixZMod_8 (k := 0) 𝓔 N (N₁ := q')) (mulNotMemNonunits (w := w) 𝓔 N ϖ R)
      (FamilyOperations.add (FamImpl.filterLocal ((m - 0 : ℕ) : ℝ≥0)) (FamImpl.smul ((4 * m + 0 : ℕ) : ℝ≥0) (FamImpl.productSubmodules fun β => (ζ β).toFamImpl)))
      (C₁ * ((m + 1) * ResidueFamilyEstimates.oneInProof sc 7)) := by
  obtain ⟨AlgebraicNumbersSurjSurjectiveClass, hHmono_23⟩ := existsSubmoduleNeZero
  refine ⟨4 * AlgebraicNumbersSurjSurjectiveClass + 208, 12, ?_⟩
  intro C c hC hc w sc g ε Θ κ m N q' _ _ 𝓔 ϖ R i₀ kl hMap invLeInv hByIdentity hε hκ hMBound_6 hLe_51 hΘ realInProof_72 hPowBound_3 hϖ hR1 hR2Impl
    hinj hbdImpl hLogBound_38 hadmImpl hPowEqLeSelfPow_13 hm hq' hmodImpl ζ hζ
  have hMaxEqLeMaxRight_3 : 8 ≤ C := by omega
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) ≤ sc.T := by linarith
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLeTransIdentity_133 : (2500 : ℝ) ≤ sc.T := le_trans ((by norm_num : (2500 : ℝ) ≤ 10 ^ 4).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num) : (10 : ℝ) ^ 4 ≤ 10 ^ 5000)) hByIdentity.1
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hUnfoldIdentity_13 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 7 := Real.rpow_nonneg hT0Impl _
  have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
  have hLogBound_37 : Real.log sc.T ≤ Θ := (Real.log_le_log hLtOfLtOfLeIdentity (isPreconnectedInProof_12.trans hadmImpl)).trans hLogBound_38
  have hS : Θ ^ C ≤ sc.T ^ (1 / 1000 : ℝ) := OneLeIffNeZeroNeZeroTheory.powBoundInProof_228 hOneStrictBound_2 hPowEqLeSelfPow_13 le_rfl
  have hPowEqBy_12 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simpa using OneLeIffNeZeroNeZeroTheory.powBoundInProof_228 (j := 1) hOneStrictBound_2 hPowEqLeSelfPow_13 (by omega)
  have hPowEqLeTrans : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := OneLeIffNeZeroNeZeroTheory.powBoundInProof_228 hOneStrictBound_2 hPowEqLeSelfPow_13 (by omega)
  have hMulLeOne_3 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hLe_51 (by linarith) (by positivity) (by linarith)
    have e2 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
      have : Θ + 1 ≤ Θ * Θ := by nlinarith only [hΘ]
      calc Θ * (Θ + 1) ≤ Θ * (Θ * Θ) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Θ ^ 3 := by ring
    linarith
  have hLogIdentity_147 : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := hLogBound_38.trans hPowEqBy_12
  have hF : 100 ≤ ⌊sc.T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have hF1Impl : (1 : ℝ) ≤ (⌊sc.T⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊sc.T⌋₊ by omega)
  have onePointZMod_41 : (⌊sc.T⌋₊ : ℝ) ≤ sc.T := Nat.floor_le hT0Impl
  have eReal_10 : sc.T ≤ 2 * (⌊sc.T⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one sc.T
    linarith
  obtain ⟨submoduleInProof_18, integerInProof_15⟩ : ∃ submoduleInProof_18 : ℕ, submoduleInProof_18 = q' * ⌊sc.T⌋₊ ^ 8 := ⟨_, rfl⟩
  have hSubmoduleNeMulNeZero : submoduleInProof_18 ≠ 0 := by rw [integerInProof_15]; exact mul_ne_zero (NeZero.ne q') (pow_ne_zero _ (by omega))
  have : NeZero submoduleInProof_18 := ⟨hSubmoduleNeMulNeZero⟩
  have hSubmoduleEqPow_3 : (submoduleInProof_18 : ℝ) = q' * (⌊sc.T⌋₊ : ℝ) ^ 8 := by rw [integerInProof_15]; push_cast; ring
  have hSubmoduleEqBy_18 : (submoduleInProof_18 : ℝ) * sc.T ^ 4 ≤ N := by
    rw [hSubmoduleEqPow_3]
    have a1 : (⌊sc.T⌋₊ : ℝ) ^ 8 ≤ sc.T ^ 8 := pow_le_pow_left₀ (by positivity) onePointZMod_41 8
    have a2 : sc.T ^ 12 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
    have hq0Impl : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    calc (q' : ℝ) * (⌊sc.T⌋₊ : ℝ) ^ 8 * sc.T ^ 4 ≤ q' * sc.T ^ 8 * sc.T ^ 4 := by gcongr
      _ = q' * sc.T ^ 12 := by ring
      _ ≤ q' * sc.T ^ c := mul_le_mul_of_nonneg_left a2 hq0Impl
      _ ≤ N := hq'
  have hLogBound_76 : Real.log submoduleInProof_18 ≤ Θ := by
    have hSubmoduleEqOneLeIffNeZero_2 : (1 : ℝ) ≤ submoduleInProof_18 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hSubmoduleNeMulNeZero
    have : (submoduleInProof_18 : ℝ) ≤ N := by
      have := mul_le_mul_of_nonneg_left (one_le_pow₀ coefficientNormInProof : (1 : ℝ) ≤ sc.T ^ 4) (by linarith : (0 : ℝ) ≤ submoduleInProof_18)
      linarith
    exact (Real.log_le_log (by linarith) this).trans hLogBound_38
  have hinj0 : Function.Injective (matrixInProof_47 ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18) := by
    intro x y hxy
    have hx0 := Finset.mem_singleton.mp x.1.2
    have hy0 := Finset.mem_singleton.mp y.1.2
    refine Prod.ext (Subtype.ext (hx0.trans hy0.symm)) (funext fun α => ?_)
    have h := congrFun hxy α
    simp only [matrixInProof_47, hx0, hy0, Pi.zero_apply, mul_zero, zero_add, Nat.cast_inj] at h
    exact ZMod.val_injective _ h
  have hB0 : ∀ x α, |(matrixInProof_47 ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 x α : ℝ)| ≤ submoduleInProof_18 := by
    intro x α
    have hx0 := Finset.mem_singleton.mp x.1.2
    simp only [matrixInProof_47, hx0, Pi.zero_apply, mul_zero, zero_add, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  have hCardEqBy : ∀ v, Le (matrixSubmodule_5 𝓔 N ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))
      (FamilyOperations.distDistBound (artinLSeries_26 m 0 v) id (famInProof (w := w) 0 v (matrixInProof_47 ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18))) (ResidueFamilyEstimates.oneInProof sc 7) :=
    fun v => matrixSubmoduleSubmodule_2 hByIdentity (by omega) hinj hinj0 hB0 hSubmoduleEqBy_18 hLogIdentity_147 hMulLeOne_3 v
  obtain ⟨hNNRealIdentity_2, hPowEqLeTrans_2⟩ := OneLeIffNeZeroNeZeroTheory.valuePos_257 sc g i₀ hLeTransIdentity_133 hϖ invLeInv.1.2
  have valuationAlgebraMap_7 : 0 < ϖ := by exact_mod_cast hNNRealIdentity_2
  have ho : 100 / (ϖ : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 7 :=
    (div_le_div_of_nonneg_right (by norm_num) hNNRealIdentity_2.le).trans hPowEqLeTrans_2
  have powLePowIffRightOfLtOne : (sc.T)⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 7 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hmono : ∀ {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {submoduleInProof_30 : ℝ},
      FamilyOperations.CoeffCondition_3 y submoduleInProof_30 (sc.T)⁻¹ → FamilyOperations.CoeffCondition_3 y submoduleInProof_30 (ResidueFamilyEstimates.oneInProof sc 7) :=
    fun h X hX => (h X hX).imp fun _ hu => ⟨hu.1, hu.2.trans powLePowIffRightOfLtOne⟩
  have hCoeffConditionIdentity_9 : ∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) ((R : ℝ) / ϖ) (ResidueFamilyEstimates.oneInProof sc 7) :=
    fun v => hmono (OneLeIffNeZeroNeZeroTheory.coeffConditionFam_5 hΘ hLe_51 hMBound_6 hm hMaxEqLeMaxRight_3 realInProof_72 hNNRealIdentity_2 hR1 hinj hbdImpl hLogBound_38 hLogBound_37 v)
  obtain ⟨hlowImpl, hlow0, R₀, hMonoIdentity_9⟩ := OneLeIffNeZeroNeZeroTheory.coeffConditionFam_4 (w := w) (sc := sc) (κ := κ) (m := m) (submoduleInProof_18 := submoduleInProof_18)
    hΘ hLe_51 hMBound_6 hMaxEqLeMaxRight_3 hNNRealIdentity_2 hR1 hLogBound_76 hLogBound_37
  obtain ⟨hNormEqBy_15, hle0⟩ := OneLeIffNeZeroNeZeroTheory.matrixSubmodule_12 (w := w) (sc := sc) (g := g) (κ := κ) (submoduleInProof_18 := submoduleInProof_18) (N₁ := q')
    (R := R) (i₀ := i₀) (kl := kl) (hMap := hMap) valuationAlgebraMap_7 hPowEqLeTrans_2
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((κ * (0 + 1) * q' : ℕ) : ℝ) / submoduleInProof_18 := ⟨_, rfl⟩
  have hSubmoduleEqPosOfNeZero : (0 : ℝ) < submoduleInProof_18 := by exact_mod_cast Nat.pos_of_ne_zero hSubmoduleNeMulNeZero
  have inlInProof_57 : 0 ≤ τ := by rw [hτ]; positivity
  have hAlgebraMapMemIdentity : ((κ * (0 + 1) * q' : ℕ) : ℝ) ≤ τ * submoduleInProof_18 := by rw [hτ]; exact (div_mul_cancel₀ _ hSubmoduleEqPosOfNeZero.ne').ge
  have hByIdentity_493 : (κ : ℝ) ≤ (⌊sc.T⌋₊ : ℝ) := by
    have hLeSelfPowIdentity_7 : (κ : ℝ) ≤ sc.T := hLe_51.trans ((le_self_pow₀ hOneStrictBound_2 (by omega)).trans hPowBound_3)
    exact_mod_cast Nat.le_floor hLeSelfPowIdentity_7
  have hMulBound_29 : τ ≤ 2 / sc.T := by
    rw [hτ, div_le_div_iff₀ hSubmoduleEqPosOfNeZero hLtOfLtOfLeIdentity, hSubmoduleEqPow_3]
    push_cast
    have hq0Impl : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have hPowEqPowLePowRight_120 : (⌊sc.T⌋₊ : ℝ) ^ 2 ≤ (⌊sc.T⌋₊ : ℝ) ^ 8 := pow_le_pow_right₀ hF1Impl (by norm_num)
    have e1 : (κ : ℝ) * sc.T ≤ (⌊sc.T⌋₊ : ℝ) * (2 * (⌊sc.T⌋₊ : ℝ)) :=
      mul_le_mul hByIdentity_493 eReal_10 hT0Impl (by positivity)
    have e2 : (κ : ℝ) * sc.T ≤ 2 * (⌊sc.T⌋₊ : ℝ) ^ 8 := by nlinarith only [e1, hPowEqPowLePowRight_120]
    have e3Impl := mul_le_mul_of_nonneg_left e2 hq0Impl
    linarith
  have hτ1 : τ ≤ 1 := hMulBound_29.trans (by rw [div_le_one hLtOfLtOfLeIdentity]; linarith)
  have hk := OneLeIffNeZeroNeZeroTheory.powBoundInProof_1839 hT inlInProof_57 hMulBound_29 hS
  have h := hHmono_23 (w := w) (sc := sc) (g := g) (κ := κ) (m := m) (k := 0) (N := N) (submoduleInProof_18 := submoduleInProof_18) (N₁ := q')
    (𝓔 := 𝓔) (matrixInProof_962 := ({0} : Finset (matrixInProof_2 κ 0 → ℤ))) (ϖ := ϖ) (R := R) (R₀ := R₀) (i₀ := i₀) (kl := kl) (hMap := hMap)
    (δ := ResidueFamilyEstimates.oneInProof sc 7) (δ' := ResidueFamilyEstimates.oneInProof sc 7) (o := ResidueFamilyEstimates.oneInProof sc 7) (e := ResidueFamilyEstimates.oneInProof sc 7) (S := Θ ^ C) (τ := τ)
    hByIdentity (by omega) valuationAlgebraMap_7 ho hS hinj hinj0 (Finset.singleton_nonempty 0) hCoeffConditionIdentity_9 (fun v => hmono (hlowImpl v))
    (fun v => hmono (hlow0 v)) hUnfoldIdentity_13 hUnfoldIdentity_13 hUnfoldIdentity_13 hCardEqBy hmodImpl inlInProof_57 hτ1 hAlgebraMapMemIdentity (hmono hMonoIdentity_9) hNormEqBy_15 ζ hζ (hle0 ζ)
  refine FamilyOperations.actInProof h ?_
  have k1Impl : 100 * (m : ℝ) * toFunToLex τ (Θ ^ C) ≤ 100 * m * (2 * ResidueFamilyEstimates.oneInProof sc 7) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have g1 : 0 ≤ (m : ℝ) * ResidueFamilyEstimates.oneInProof sc 7 := by positivity
  have g2 : 0 ≤ (AlgebraicNumbersSurjSurjectiveClass : ℝ) * ((m : ℝ) * ResidueFamilyEstimates.oneInProof sc 7) := by positivity
  push_cast
  linarith only [k1Impl, g1, g2, hUnfoldIdentity_13]

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2
