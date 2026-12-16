module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.SaturatedSystems.CoefficientNormLeTrans
public import P.GaloisReductionEstimates.RationalBoxSums.UnivCardFam
public import P.BoxTileEstimates.SaturatedSystems.ExpLeMul
public import P.BoxTileEstimates.SaturatedSystems.PowLeLog
public import P.BoxTileEstimates.SaturatedSystems.PowBound2
public import P.ResidueBoxFamilies.UniformVariables.PowLeLog2
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

theorem castIdentity_39 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (h : a = b)
    (J : w.AtTopMeasureCondition sc q a) : (cast (congrArg (fun c => w.AtTopMeasureCondition sc q c) h) J).toNeZeroSubmoduleZModDigitsData.toFamImpl = J.toNeZeroSubmoduleZModDigitsData.toFamImpl := by
  subst h
  rfl

theorem existsLogExp_7 (hTS : CoefficientNets.ArtinLSeriesCondition) (hdropHyp : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) (hfull : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.AtTopMeasureCondition sc q (rangeIndicator_2 g f)) (J' : ∀ l : Fin (r + 1), w.AtTopMeasureCondition sc q' (rangeIndicator_3 g f r l)),
      FamilyOperations.CondSuccCondition (famZMod_6 r 0 J q' ϖ R)
        (FamImpl.smul (10 * r : ℝ≥0) (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (J' α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (Θ ^ (-(A : ℝ)))) :
    ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ (U : Finset ℕ) (n' : ℕ), r ≤ n' → n' ≤ sc.n →
      (∀ i ∈ U, i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.AtTopMeasureCondition sc q (rangeIndicator_2 g fun i => if i ∈ U then n' else 0))
      (J' : ∀ l : Fin (r + 1), w.AtTopMeasureCondition sc q' (filterIndicator g U r l)),
      FamilyOperations.CondSuccCondition (FamilyOperations.univCard (5 * r : ℝ≥0) (famZMod_6 r 0 J q' ϖ R))
        (FamImpl.smul (r : ℝ≥0) (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (J' α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (Θ ^ (-(A : ℝ))) := by
  obtain ⟨hHfull, hF⟩ := hfull
  obtain ⟨hHdropHyp_2, hR⟩ := TsubLeTsubRightTsubLeSelfTheory.powLeLog_19 hdropHyp
  refine ⟨max (max hHfull hHdropHyp_2) 2, ?_⟩
  intro ce hce A
  obtain ⟨C₁, c₁, h1⟩ := hF ce (by omega) (A + 1)
  obtain ⟨matrixInProof_11, houseCoeff⟩ := hR ce (by omega)
  obtain ⟨cF, hNeZeroMeasurableCondition⟩ := BoxShearEstimates.MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hdropHyp ce
  obtain ⟨subalgebraMatrixOfReal, hE⟩ := TsubLeTsubRightTsubLeSelfTheory.powBoundInProof_559 A
  refine ⟨max C₁ 1, max (max (max c₁ matrixInProof_11) (max cF subalgebraMatrixOfReal)) 11, ?_⟩
  intro w sc g hAddLeFoldl hCardEqBy_6 hG hByIdentity hPowEqPowLePowRight he Θ r hr1 hrn realInProof_61 hΘ hPowBound_3 logInProof_151 hNeZeroIffExists_11 hη ϖ i₀ hi₀ hK hϖ U n' hFinrankLinearMap hfLe hU
    R hR1 hR2Impl q q' _ _ hq2Impl hqqImpl differentiableOnEqExp hq' J J'
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hG1Impl : (1 : ℝ) ≤ sc.G := coefficientNormInProof.trans sc.maxBound
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowBound_72 : sc.T ≤ g.β := le_trans (le_self_pow₀ coefficientNormInProof (by omega)) hCardEqBy_6.2.2.1
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hY : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (by linarith [TsubLeTsubRightTsubLeSelfTheory.logBound_36 sc]) _
  have hKLeMax : ∀ k, k ≤ max (max (max c₁ matrixInProof_11) (max cF subalgebraMatrixOfReal)) 11 →
      (g.β * sc.T) ^ k ≤ (g.β * sc.T) ^ max (max (max c₁ matrixInProof_11) (max cF subalgebraMatrixOfReal)) 11 :=
    fun k hk => pow_le_pow_right₀ logInProof_149 hk
  have hCr : (1 : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast le_max_right C₁ 1)
  have hPowBound_79 : ∀ k, k ≤ max (max (max c₁ matrixInProof_11) (max cF subalgebraMatrixOfReal)) 11 → sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ q' := by
    intro k hk
    have h1Impl : sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤
        sc.Y ^ sc.n * (g.β * sc.T) ^ max (max (max c₁ matrixInProof_11) (max cF subalgebraMatrixOfReal)) 11 :=
      mul_le_mul_of_nonneg_left (hKLeMax k hk) hY
    have h2' := le_mul_of_one_le_left
      (mul_nonneg hY (pow_nonneg (by linarith : (0 : ℝ) ≤ g.β * sc.T) (max (max (max c₁ matrixInProof_11) (max cF subalgebraMatrixOfReal)) 11))) hCr
    rw [mul_assoc] at hq'
    linarith
  have logInProof_150 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hPowEqPowLePowRight_4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have hLogIdentity_186 : Real.log q' ≤ sc.T := by linarith
  have hPowEqBy_609 : (q' : ℝ) * sc.T ^ 10 ≤ q := by
    have h3 : (1 : ℝ) ≤ 3 ^ r * (r + 1) := by
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := r)
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have hCastPosIdentity_2 : (0 : ℝ) ≤ q' * sc.T ^ 10 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hT0Impl.le _)
    calc (q' : ℝ) * sc.T ^ 10 = (q' * sc.T ^ 10) * 1 := by ring
      _ ≤ (q' * sc.T ^ 10) * (3 ^ r * (r + 1)) := mul_le_mul_of_nonneg_left h3 hCastPosIdentity_2
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := hqqImpl
  have hf_le : ∀ i, (fun i => if i ∈ U then n' else 0) i ≤ sc.n := by
    intro i
    dsimp only
    split_ifs <;> omega
  have hHfLe_2 : ∀ i, (fun i => if i ∈ U then n' else 0) i ≠ 0 →
      i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) := by
    intro i hi
    dsimp only at hi
    by_cases h : i ∈ U
    · exact hU i h
    · simp [h] at hi
  have hst : ∀ l : ℕ, MeasurableCondition sc.n (rangeIndicator_3 g (fun i => if i ∈ U then n' else 0) r l) :=
    fun l => TsubLeTsubRightTsubLeSelfTheory.measurableCondition_4 (TsubLeTsubRightTsubLeSelfTheory.measurableConditionGt_9 g U n' r l) hfLe
  have hle : ∀ l : ℕ, ∀ j μ, rangeIndicator_3 g (fun i => if i ∈ U then n' else 0) r l j μ ≤ 1 :=
    fun l => TsubLeTsubRightTsubLeSelfTheory.rangeIndicatorLeOne g _ hr1 l
  have hon : ∀ l : ℕ, g.LamCondition (rangeIndicator_3 g (fun i => if i ∈ U then n' else 0) r l) :=
    fun l => TsubLeTsubRightTsubLeSelfTheory.rangeIndicator_8 g _ r l
  have hArithmeticActionMemSubmodule : g.β⁻¹ ≤ sc.τ := hAddLeFoldl.1.2
  have withZeroInProof : SubringOrderExponentTestData cF sc g sc.T := TsubLeTsubRightTsubLeSelfTheory.coefficientNormOneLePow (by omega) hCardEqBy_6
  have errInProof_15 : (g.β * sc.T) ^ cF ≤ sc.G := (hKLeMax cF (by omega)).trans hG
  have labOfApply : ∀ l : Fin (r + 1), w.AtTopMeasureCondition sc q' (rangeIndicator_3 g (fun i => if i ∈ U then n' else 0) r l) := fun l =>
    (hNeZeroMeasurableCondition w sc g withZeroInProof errInProof_15 he hArithmeticActionMemSubmodule _ q' (hst l) (hon l) (hle l) (hPowBound_79 cF (by omega)) hLogIdentity_186).some
  have hHfLe_3 : ∀ l : Fin (r + 1),
      w.AtTopMeasureCondition sc q' (fun j μ => rangeIndicator_3 g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) := fun l =>
    (hNeZeroMeasurableCondition w sc g withZeroInProof errInProof_15 he hArithmeticActionMemSubmodule _ q' (TsubLeTsubRightTsubLeSelfTheory.measurableConditionGtSub _ (hst l)) (TsubLeTsubRightTsubLeSelfTheory.lamConditionGtSub _ (hon l))
      (fun j μ => tsub_le_self.trans (hle l j μ)) (hPowBound_79 cF (by omega)) hLogIdentity_186).some
  have hi₀' : ⌈(C₁ : ℝ) * Real.log Θ / g.η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    have hl : 0 ≤ Real.log Θ := Real.log_nonneg hOneStrictBound_2
    have hC : (C₁ : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left C₁ 1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hl) g.hValuePos_2.le
  have hPowEqBy_219 : (C₁ : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c₁ ≤ q' := by
    have hC : (C₁ : ℝ) ^ r ≤ ((max C₁ 1 : ℕ) : ℝ) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_max_left C₁ 1) r
    have hb : 0 ≤ (g.β * sc.T) ^ c₁ := pow_nonneg (by linarith) _
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hC hY) (hKLeMax c₁ (by omega)) hb
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hY)).trans hq'
  have hA := h1 w sc g (TsubLeTsubRightTsubLeSelfTheory.coefficientNormLeTrans_3 (by omega) hAddLeFoldl) (TsubLeTsubRightTsubLeSelfTheory.coefficientNormOneLePow (by omega) hCardEqBy_6)
    ((hKLeMax c₁ (by omega)).trans hG) hByIdentity ((pow_le_pow_right₀ hG1Impl (by omega)).trans hPowEqPowLePowRight) he Θ r hr1 hrn realInProof_61 hΘ
    ((pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowBound_3) logInProof_151 hNeZeroIffExists_11 hη ϖ i₀ hi₀' hK hϖ
    (fun i => if i ∈ U then n' else 0) hf_le hHfLe_2 R hR1 hR2Impl q q' hqqImpl differentiableOnEqExp hPowEqBy_219 J labOfApply
  have hUnivCardIdentity := FamilyOperations.CondSuccCondition.univCard (5 * r : ℝ≥0) hA
  have hB := TsubLeTsubRightTsubLeSelfTheory.univCardFam (w := w) (10 * r : ℝ≥0) (1 / 2)
    (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (labOfApply α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl)
  rw [show (10 * r : ℝ≥0) * (1 / 2) = 5 * r by apply NNReal.eq; push_cast; ring] at hB
  have hHfLe : ParWidthFactorialBoundTestData hHdropHyp_2 sc g := TsubLeTsubRightTsubLeSelfTheory.coefficientNormLeTrans_3 (by omega) hAddLeFoldl
  have hLogLeR : SubringOrderExponentTestData matrixInProof_11 sc g sc.T := TsubLeTsubRightTsubLeSelfTheory.coefficientNormOneLePow (by omega) hCardEqBy_6
  have emptyInProof_10 : (g.β * sc.T) ^ matrixInProof_11 ≤ sc.G := (hKLeMax matrixInProof_11 (by omega)).trans hG
  have mulLeAdd : ∀ l : Fin (r + 1),
      FamilyOperations.CondSuccCondition (FamilyOperations.univCard (1 / 2) (labOfApply l).toNeZeroSubmoduleZModDigitsData.toFamImpl) (hHfLe_3 l).toNeZeroSubmoduleZModDigitsData.toFamImpl (ResidueFamilyEstimates.oneInProof sc 4) := fun l =>
    houseCoeff w sc g hHfLe hLogLeR emptyInProof_10 hByIdentity he _ n' hfLe (TsubLeTsubRightTsubLeSelfTheory.measurableConditionGt_9 g U n' r l) (hle l) (hon l) i₀ _
      (TsubLeTsubRightTsubLeSelfTheory.expLeMul_3 g hK) (TsubLeTsubRightTsubLeSelfTheory.expLeMul g sc.tEqLeSelfPowLe) (TsubLeTsubRightTsubLeSelfTheory.rangeIndicatorNeIco g U n' r l i₀ ϖ hϖ hU)
      q q' hq2Impl hPowEqBy_609 differentiableOnEqExp (hPowBound_79 matrixInProof_11 (by omega)) (labOfApply l) (hHfLe_3 l)
  have hUnfoldIdentity_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 4 := Real.rpow_nonneg hT0Impl.le _
  have hC := RpowAddOneIooSubsetIccSelfTheory.univCardGtCard (θ := 1 / 2) hUnfoldIdentity_2 (fun α : Unit × Fin (r + 1) => labOfApply α.2)
    (fun α => hHfLe_3 α.2) (fun α => mulLeAdd α.2)
  have hC' := FamilyOperations.CondSuccCondition.smul (10 * r : ℝ≥0) hC
  have hminImpl : ∀ l : Fin (r + 1), filterIndicator g U r l =
      (10 : ℝ≥0) • (fun j μ => rangeIndicator_3 g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) := by
    intro l
    rw [TsubLeTsubRightTsubLeSelfTheory.rangeIndicatorEqFilterIndicator g U hr1 hFinrankLinearMap l, smul_smul]
    norm_num
  have hD := RpowAddOneIooSubsetIccSelfTheory.famGtCard_2 (10 : ℝ≥0) (fun α : Unit × Fin (r + 1) => hHfLe_3 α.2)
    (fun α => cast (congrArg (fun b => w.AtTopMeasureCondition sc q' b) (hminImpl α.2)) (J' α.2))
  have hD' := FamilyOperations.CondSuccCondition.smul (r : ℝ≥0) hD
  have hFamGt_6 : (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) =>
      (cast (congrArg (fun b => w.AtTopMeasureCondition sc q' b) (hminImpl α.2)) (J' α.2)).toNeZeroSubmoduleZModDigitsData.toFamImpl) =
      FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (J' α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl := by
    congr 1
    funext α
    exact castIdentity_39 (hminImpl α.2) (J' α.2)
  intro X hX
  have e1 := hUnivCardIdentity X hX
  have e2 := hB X hX
  have e3Impl := hC' X hX
  have e4 := hD' X hX
  rw [hFamGt_6] at e4
  have hd : (FamImpl.smul (10 * r : ℝ≥0) (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (hHfLe_3 α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X =
      (FamImpl.smul (r : ℝ≥0) (FamImpl.smul 10 (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (hHfLe_3 α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl))).Y X := by
    show (10 * r : ℝ≥0) • _ = (r : ℝ≥0) • (10 : ℝ≥0) • _
    rw [smul_smul, mul_comm]
  rw [← hd] at e4
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = ((r + 1 : ℕ) : ℝ) := by simp
  rw [hcard] at e3Impl e4
  have hEImpl := hE sc ce (by omega) he Θ r realInProof_61 hΘ ((pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowBound_3)
  have htriImpl := dist_triangle4 ((FamilyOperations.univCard (5 * r : ℝ≥0) (famZMod_6 r 0 J q' ϖ R)).Y X)
    ((FamilyOperations.univCard (5 * r : ℝ≥0) (FamImpl.smul (10 * r : ℝ≥0)
      (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (labOfApply α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl))).Y X)
    ((FamImpl.smul (10 * r : ℝ≥0) (FamilyOperations.univCard (1 / 2)
      (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (labOfApply α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl))).Y X)
    ((FamImpl.smul (10 * r : ℝ≥0) (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (hHfLe_3 α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X)
  have hIsUpperTriangularEqBlockTriangular := dist_triangle ((FamilyOperations.univCard (5 * r : ℝ≥0) (famZMod_6 r 0 J q' ϖ R)).Y X)
    ((FamImpl.smul (10 * r : ℝ≥0) (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (hHfLe_3 α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X)
    ((FamImpl.smul (r : ℝ≥0) (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (J' α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X)
  linarith

end ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory
