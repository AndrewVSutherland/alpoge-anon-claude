module
public import P.ResidueBoxFamilies.CoefficientNets.FamMatrix
public import P.GaloisReductionEstimates.UniformModularVariables.HXDist
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

namespace FloorNonnegRpowNegOneTheory

theorem cardLeIcc {κ m N : ℕ} [NeZero N] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} (hinj : Function.Injective (matrixInProof_47 𝓔 N)) {qInProof : ℝ}
    (hR : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (hR0Impl : 0 ≤ qInProof) :
    (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) ≤ (2 * qInProof + 1) ^ (κ * (m + 1)) := by
  have hmem : ∀ x α, matrixInProof_47 𝓔 N x α ∈ Finset.Icc (-⌊qInProof⌋) ⌊qInProof⌋ := by
    intro x α
    have h := hR x α
    rw [Finset.mem_Icc]
    constructor
    · have h1 : ((-(matrixInProof_47 𝓔 N x α) : ℤ) : ℝ) ≤ qInProof := by
        have := neg_abs_le ((matrixInProof_47 𝓔 N x α : ℤ) : ℝ)
        push_cast
        linarith
      have h2 : -(matrixInProof_47 𝓔 N x α) ≤ ⌊qInProof⌋ := Int.le_floor.mpr h1
      linarith
    · exact Int.le_floor.mpr (le_trans (le_abs_self _) h)
  let f : CoeffEvalCondition 𝓔 N → (matrixInProof_2 κ m → Finset.Icc (-⌊qInProof⌋) ⌊qInProof⌋) := fun x α => ⟨matrixInProof_47 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    exact congrArg Subtype.val (congrFun hxy α)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have hMatrixBound_9 : Fintype.card (matrixInProof_2 κ m) = κ * (m + 1) := by
    simp only [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
  rw [hMatrixBound_9] at hc
  have hF0 : 0 ≤ ⌊qInProof⌋ := Int.floor_nonneg.mpr hR0Impl
  have h0 : 0 ≤ ⌊qInProof⌋ + 1 - -⌊qInProof⌋ := by omega
  have e : (((⌊qInProof⌋ + 1 - -⌊qInProof⌋).toNat : ℕ) : ℝ) = 2 * (⌊qInProof⌋ : ℝ) + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    push_cast
    ring
  have hfl := Int.floor_le qInProof
  have hc' : (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) ≤ (((⌊qInProof⌋ + 1 - -⌊qInProof⌋).toNat : ℕ) : ℝ) ^ (κ * (m + 1)) := by
    exact_mod_cast hc
  rw [e] at hc'
  refine hc'.trans (pow_le_pow_left₀ ?_ (by linarith) _)
  have : (0 : ℝ) ≤ (⌊qInProof⌋ : ℝ) := by exact_mod_cast hF0
  linarith

theorem gcdCondition_2 : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem rpowNonnegLe (v : SpecAlgebraicClosureCarrier) : (padicIntDistinct v : ℝ) ≤ 4 := by
  cases v <;> norm_num [padicIntDistinct]

end FloorNonnegRpowNegOneTheory

open FloorNonnegRpowNegOneTheory

theorem powBoundInProof_589 : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {ε Θ : ℝ} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {ϖ : ℝ≥0}
      {R i₀ : ℕ},
    ParWidthFactorialBoundTestData c sc g → ResidueFamilyEstimates.TendstoNhdsCondition sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (matrixInProof_47 𝓔 N) →
    (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    FamilyOperations.distLeAdd (mulNotMemNonunits (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ResidueFamilyEstimates.oneInProof sc 7) := by
  refine ⟨5, 2, fun C c submoduleMatrix_28 hc2Impl => ?_⟩
  intro w sc g ε Θ κ m N _ 𝓔 ϖ R i₀ hAddLeFoldl hscImpl hε hκ hm hLe_51 hΘ realInProof_72 hPowBound_3 hϖ hRpowNonneg hRT hinj hB hLogBound_38 hadmImpl
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hZeroLtIffIdentity : (0 : ℝ) < Θ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have inlInr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNe : (N : ℝ) ≤ Real.exp Θ := by
    calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log inlInr).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.mpr hLogBound_38
  have hC0Impl : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hCm : (C : ℝ) ^ m ≤ Θ ^ m := pow_le_pow_left₀ hC0Impl realInProof_72 m
  have realInProof_62 : (κ : ℝ) * m ≤ Θ ^ 2 := by
    rw [sq]; exact mul_le_mul hLe_51 hm hm0 hFrameIdentity_4
  have hPowEqOneLePow_25 : ((κ : ℝ) * m) ^ C ≤ (Θ ^ 2) ^ C := pow_le_pow_left₀ (by positivity) realInProof_62 C
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.exp Θ * Θ ^ m * (Θ ^ 2) ^ C := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by
    have a : 1 ≤ Real.exp Θ := Real.one_le_exp hFrameIdentity_4
    have b : 1 ≤ Θ ^ m := one_le_pow₀ hOneStrictBound_2
    have c' : 1 ≤ (Θ ^ 2) ^ C := one_le_pow₀ (one_le_pow₀ hOneStrictBound_2)
    rw [hP]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Real.exp Θ * Θ ^ m * (Θ ^ 2) ^ C :=
        mul_le_mul (mul_le_mul a b zero_le_one (by linarith)) c' zero_le_one (by positivity)
  have hPowEqBy_686 : (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ P := by
    rw [hP]
    exact mul_le_mul (mul_le_mul hNe hCm (by positivity) (Real.exp_pos _).le) hPowEqOneLePow_25 (by positivity)
      (by positivity)
  have hUnivEqHcard := cardLeIcc hinj hB (by positivity)
  have hcard3 : (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) ≤ (3 * P) ^ (κ * (m + 1)) :=
    hUnivEqHcard.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hLogBound_55 : Real.log Θ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Θ)
    linarith
  have hLogEqLogNonneg_64 : 0 ≤ Real.log Θ := Real.log_nonneg hOneStrictBound_2
  have heq : Real.log (3 * P) = Real.log 3 + Θ + m * Real.log Θ + C * (2 * Real.log Θ) := by
    rw [hP, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_exp, Real.log_pow, Real.log_pow,
      Real.log_pow]
    · push_cast
      ring
    all_goals positivity
  have hLogEqBy_188 : Real.log (3 * P) ≤ 4 * Θ ^ 2 := by
    rw [heq]
    have realInProof_36 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have h1 : (m : ℝ) * Real.log Θ ≤ Θ * Θ := mul_le_mul hm hLogBound_55 hLogEqLogNonneg_64 hFrameIdentity_4
    have h2 : (C : ℝ) * (2 * Real.log Θ) ≤ Θ * (2 * Θ) := mul_le_mul realInProof_72 (by linarith) (by linarith) hFrameIdentity_4
    have h3 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ hFrameIdentity_4
    linarith
  have hcard : Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ Θ ^ C := by
    rcases Nat.eq_zero_or_pos (Fintype.card (CoeffEvalCondition 𝓔 N)) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · have injectivePos_2 : (0 : ℝ) < Fintype.card (CoeffEvalCondition 𝓔 N) := by exact_mod_cast hpos
      have h1 := Real.log_le_log injectivePos_2 hcard3
      rw [Real.log_pow] at h1
      have hk : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
        push_cast
        have hm1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
        have := mul_le_mul hLe_51 hm1 (by positivity) hFrameIdentity_4
        linarith
      have hAlgebraMapNeZero : 0 ≤ Real.log (3 * P) := Real.log_nonneg (by linarith)
      have h2 : ((κ * (m + 1) : ℕ) : ℝ) * Real.log (3 * P)       ≤ 8 * Θ ^ 4 := by
        calc ((κ * (m + 1) : ℕ) : ℝ) * Real.log (3 * P) ≤ 2      * Θ ^ 2 * (4 * Θ ^ 2) :=
              mul_le_mul hk hLogEqBy_188 hAlgebraMapNeZero (by positivity)
          _ = 8 * Θ ^ 4 := by ring
      have h5 : Θ ^ 5 ≤ Θ ^ C := pow_le_pow_right₀ hOneStrictBound_2 submoduleMatrix_28
      have h8Impl : 8 * Θ ^ 4 ≤ Θ ^ 5 := by
        have e : Θ ^ 5 = Θ * Θ ^ 4 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) (by       positivity)
      linarith
  have hz : ∀ i : Fin 3, FamilyOperations.distLeAdd (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 𝓔 N)))
      (Θ ^ C) (8 * m) 0 := by
    intro i
    have h := FamilyOperations.smulInProof (padicIntDistinct (artinLSeriesFilter_2 i))
      (NcardUnivNcardImageLeTheory_2.hXDist_3 (w := w) (artinLSeriesFilter_2 i) (matrixInProof_47 𝓔 N) hcard)
    refine FamilyOperations.hXValueNonneg h ?_ (by simp)
    have := mul_le_mul_of_nonneg_right (rpowNonnegLe (artinLSeriesFilter_2 i)) (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith
  have hExpPosIdentity := g.hValuePos
  have hValueNeZero_16 : (0 : ℝ) < ϖ := by
    rw [hϖ]
    have := Real.exp_pos (i₀ * g.η)
    positivity
  have hNNRealIdentity_2 : 0 < ϖ := by exact_mod_cast hValueNeZero_16
  have hInjBound := FamilyOperations.hXSub injectiveInProof_2 gcdCondition_2 (by norm_num : 0 < 3) hNNRealIdentity_2 R hz
  have hΛ : ((3 : ℝ≥0) : ℝ) * (8 * m) ≤ 100 * m := by
    push_cast
    linarith
  have hT : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 hc2Impl).trans hPowBound_3
  have hcoordEach_2 : (10000 : ℝ) ≤ sc.T := by
    have : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hΘ 2
    norm_num at this
    linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := by
    unfold ZeroFreeHalfPlane.ParWidthFactorialBoundTestData ZeroFreeHalfPlane.SubringOrderExponentTestData at hAddLeFoldl
    exact hAddLeFoldl.2.2.2.1
  have he : ((3 : ℝ≥0) : ℝ) * (0 + 2 / (ϖ : ℝ)) ≤ ResidueFamilyEstimates.oneInProof sc 7 := by
    have hErrBound : sc.T⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 7 := by
      unfold ResidueFamilyEstimates.oneInProof
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have hT2Impl : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hc2Impl
    have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.hValuePos_2; positivity)
    have hLe_57 : 2 / 5 * sc.T ^ 2 ≤ (ϖ : ℝ) := by
      rw [hϖ]
      have h1 : sc.T ^ 2 ≤ g.β := hT2Impl.trans hβ
      have h2 := mul_le_mul_of_nonneg_left he1 hExpPosIdentity.le
      linarith
    have hinv : sc.T⁻¹ * sc.T ^ 2 = sc.T := by field_simp
    have h3 := mul_le_mul_of_nonneg_left hLe_57 (inv_nonneg.mpr hLtOfLtOfLeIdentity.le)
    have h4 : 2 / (ϖ : ℝ) ≤ 1 / 3 * sc.T⁻¹ := by
      rw [div_le_iff₀ hValueNeZero_16]
      linarith
    push_cast
    linarith
  exact FamilyOperations.hXValueNonneg (FamilyOperations.univCard_4 _ (FamilyOperations.smulInProof 3 hInjBound)) hΛ he

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2
