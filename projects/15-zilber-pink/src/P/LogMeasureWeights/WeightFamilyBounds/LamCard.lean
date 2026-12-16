module
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZModLamLamData
public import P.LogMeasureWeights.WeightFamilyBounds.FinsuppWeightApplyEq
public import P.LogMeasureWeights.InterlacedWeightRecursion.ToNNRealEqLam

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory ZeroFreeHalfPlane.CoeNnrealRealOfBoundTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (IsSymmSubCondition : PrimePowerFiltrationSystem D)


theorem lamCard (hw : IooCondition) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : LamValuePosKPosLamData t lam e S k i₀ n om) {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136))
    {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) :
    Nonempty (SubmoduleZModLamLamData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e k om N' (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) δ) := by
  classical
  have ht0Impl : 0 < t := h.valuePos_5
  have hpos : ∀ μ ∈ windowRange p, 0 < μ := fun μ hμ => one_pos.trans (oneStrictBound hw hμ).1
  have hLogEqLogNonneg_2 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hng : (i₀ : ℝ) + 3 ≤ n := by
    have h1 := h.hNBound
    have h2 : 0 < 1 / (2 * e) := by have := h.valuePos; positivity
    linarith
  have hi₀ : i₀ ≤ n := by exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith [(Nat.cast_nonneg i₀ : (0 : ℝ) ≤ i₀)] : (1 : ℝ) ≤ n)
  set tt : ℝ≥0 := t.toNNReal with toNNRealInProof_32
  have httImpl : (tt : ℝ) = t := Real.coe_toNNReal t ht0Impl.le
  obtain ⟨hpS, hqS, hAddLeX, hExpEqTransLe⟩ := measurableConditionLam h
  obtain ⟨-, -, hcSImpl, -⟩ := measurableConditionLam_2 h
  obtain ⟨hPowEqLtTwoPowSelf, hAlgebraMapEqHb⟩ := measurableConditionToNNReal h
  obtain ⟨hALeL, hAlgebraMapLeT, ofMulPow_3, haN⟩ := AeOfAllMinLtIffTheory.measurableConditionToNNReal_2 h
  have hom : MeasurableCondition n om := monotoneOfApply h.of_applyInProof hi₀
  obtain ⟨Bc, hBc⟩ := hcSImpl.2.1
  obtain ⟨Bp, hBLtP⟩ := hpS.2.1
  have hMatrixZModIdentity_6 : ∀ μ, (AeOfAllMinLtIffTheory.matrixZMod t μ : ℝ) ≤ t := fun μ => by
    simp only [AeOfAllMinLtIffTheory.matrixZMod, Real.coe_toNNReal']; exact max_le (min_le_right _ _) ht0Impl.le
  have hMatrixZModEqToNNRealLeToNNReal : ∀ μ, AeOfAllMinLtIffTheory.matrixZMod t μ ≤ tt := fun μ => Real.toNNReal_le_toNNReal (min_le_right _ _)
  have hMatrixZModIdentity : ∀ μ ∈ windowRange p, (AeOfAllMinLtIffTheory.matrixZMod t μ : ℝ) ≤ μ := fun μ hμ => by
    simp only [AeOfAllMinLtIffTheory.matrixZMod, Real.coe_toNNReal']; exact max_le (min_le_left _ _) (hpos μ hμ).le
  have hMeasurableEqMeasurableId : Measurable (AeOfAllMinLtIffTheory.matrixZMod t) := (measurable_id.min measurable_const).real_toNNReal
  have halImpl : ∀ μ, 0 < μ → t * ToNNRealZeroKPosTheory.coeffGt t μ = min μ t := fun μ hμ => by
    simp only [ToNNRealZeroKPosTheory.coeffGt, minMax, max_eq_left hμ.le]
    rw [mul_min_of_nonneg _ _ ht0Impl.le, mul_one, mul_div_cancel₀ _ ht0Impl.ne', min_comm]
  have hAddLeArithmetic_2 : ∀ μ, 0 ≤ ToNNRealZeroKPosTheory.coeffGt t μ := fun μ => by
    simp only [ToNNRealZeroKPosTheory.coeffGt, minMax]; exact le_min zero_le_one (div_nonneg (le_max_right _ _) ht0Impl.le)
  have hτ1 : ∀ m, ∀ μ ∈ windowRange p, ((pS t lam e om n m μ - lamInProof_6 t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    obtain ⟨hp, hq, -⟩ := lamEqCoeffGt h (hpos μ hμ) m
    have h1 := SpaceIsCompactCondition.cardLePow_2 (orderReductionHypothesesCoeffGt h (hpos μ hμ)) m
    have h2 := hAddLeArithmetic_2 μ
    have h3 : pS t lam e om n m μ ≤ lamInProof_6 t lam e om n m μ + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast; rw [hp, hq]; unfold SpaceIsCompactCondition.p; linarith
    exact_mod_cast tsub_le_iff_left.2 h3
  have hLamIdentity_29 : ∀ m, ∀ μ ∈ windowRange p, lamInProof_6 t lam e om n m μ ≤ pS t lam e om n m μ :=
    fun m μ hμ => (lamBound_6 h m (hpos μ hμ)).1.1
  have powBoundInProof_214 : ∀ m, ∀ μ ∈ windowRange p, toNNRealInProof_7 e om m μ ≤ toNNRealLam t lam e om m μ :=
    fun m μ hμ => (lamBound_6 h m (hpos μ hμ)).2.2.2.1
  have hb1 : ∀ m, ∀ μ ∈ windowRange p, ((toNNRealLam t lam e om m μ - toNNRealInProof_7 e om m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    obtain ⟨hX, hY⟩ := toNNRealEqCoeffGt t lam e om m μ
    obtain ⟨h1, h2⟩ := SpaceIsCompactCondition.subLeMax_2 (orderReductionHypothesesCoeffGt h (hpos μ hμ)) m
    have h3 : toNNRealLam t lam e om m μ ≤ toNNRealInProof_7 e om m μ + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast
      simp only [toNNRealLam, toNNRealInProof_7]; rw [hX, hY]; linarith
    exact_mod_cast tsub_le_iff_left.2 h3
  have hErrBound : ∀ R : ℝ, R ≤ n * (t * 1 * Real.log p) →
      4 * n * (N'.card : ℝ)⁻¹ * R + δ ≤ t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) := by
    intro R hR
    have hc : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have h1 : (n : ℝ) * R ≤ t * M ^ 2 := by
      calc (n : ℝ) * R ≤ n * (n * (t * 1 * Real.log p)) := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n)
        _ = t * (n * (n * Real.log p)) := by ring
        _ ≤ t * (M * M) := mul_le_mul_of_nonneg_left
            (mul_le_mul hn hnp (mul_nonneg (Nat.cast_nonneg n) hLogEqLogNonneg_2) (by linarith)) ht0Impl.le
        _ = t * M ^ 2 := by ring
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h2 : 1 ≤ t * M ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    nlinarith [mul_nonneg hc (by linarith : (0 : ℝ) ≤ t * M ^ 2), mul_le_mul_of_nonneg_right h2 hδ.le]
  have hSLeUniv : ∀ g : ℝ, g ≤ n * (1 * 1 * Real.log p) →
      (N'.card : ℝ)⁻¹ * √(2 * g) + δ ≤ 10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ) := by
    intro g hg
    have hc : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h1 : √(2 * g) ≤ 10 * M ^ 2 := by
      calc √(2 * g) ≤ √((10 * M ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 10 * M ^ 2 := Real.sqrt_sq (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_right hM2 hδ.le]
  have hLamBound_5 : cardEqT p n (pS t lam e om n - lamInProof_6 t lam e om n) (pS t lam e om n - lamInProof_6 t lam e om n) ≤
      n * (1 * 1 * Real.log p) := rangeLeLog_7 zero_le_one zero_le_one hτ1 hτ1
  have hgb : cardEqT p n (toNNRealLam t lam e om - toNNRealInProof_7 e om) (toNNRealLam t lam e om - toNNRealInProof_7 e om) ≤
      n * (1 * 1 * Real.log p) := rangeLeLog_7 zero_le_one zero_le_one hb1 hb1
  let hFinrankEqDiscr : ℕ → ℝ → ℝ≥0 := fun m μ =>
    if lamInProof_6 t lam e om n m μ < pS t lam e om n m μ then tt * (lamInProof_8 t lam e om n m μ - lamInProof_7 t lam e om n m μ) else 0
  have hByIdentity_339 : ∀ m μ, lamInProof_6 t lam e om n m μ < pS t lam e om n m μ → m < n := by
    intro m μ hlt
    by_contra hm
    rw [hpS.2.2.2 m (not_lt.1 hm)] at hlt
    exact (not_lt_zero hlt)
  have hNatDegreeStrictBound_2 : ∀ m, ∀ μ ∈ windowRange p, (hFinrankEqDiscr m μ : ℝ) ≤ min μ t := by
    intro m μ hμ
    have hμ0 := hpos μ hμ
    by_cases hlt : lamInProof_6 t lam e om n m μ < pS t lam e om n m μ
    · have hm := hByIdentity_339 m μ hlt
      obtain ⟨hp, hq, hx, -⟩ := lamEqCoeffGt h hμ0 m
      obtain ⟨hLam_33, hLam_35, -⟩ := hx hm
      have hxy := (lamBound_6 h m hμ0).2.1.1
      have hτ : 0 < SpaceIsCompactCondition.rankLeMinpoly e (ToNNRealZeroKPosTheory.coeffGt t μ) (ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ) (ToNNRealZeroKPosTheory.iioIffEval om μ) m := by
        have : (lamInProof_6 t lam e om n m μ : ℝ) < pS t lam e om n m μ := by exact_mod_cast hlt
        rw [hp, hq] at this; unfold SpaceIsCompactCondition.p at this; linarith
      obtain ⟨-, hd⟩ := SpaceIsCompactCondition.minEqLeftLe (orderReductionHypothesesCoeffGt h hμ0) m hm hτ
      have hvalImpl : (hFinrankEqDiscr m μ : ℝ) = t * ((lamInProof_8 t lam e om n m μ : ℝ) - lamInProof_7 t lam e om n m μ) := by
        simp only [hFinrankEqDiscr, hlt, ↓reduceIte]; push_cast [NNReal.coe_sub hxy, httImpl]; ring
      rw [hvalImpl, ← halImpl μ hμ0, hLam_33, hLam_35]
      unfold SpaceIsCompactCondition.d at hd
      exact mul_le_mul_of_nonneg_left hd ht0Impl.le
    · simp only [hFinrankEqDiscr, hlt, ↓reduceIte, NNReal.coe_zero]; exact le_min hμ0.le ht0Impl.le
  have hMeasurableIdentity_6 : ∀ m, Measurable (hFinrankEqDiscr m) := fun m =>
    Measurable.ite (measurableSet_lt (hqS.1 m) (hpS.1 m))
      (measurable_const.mul ((hAddLeX.1 m).sub (hExpEqTransLe.1 m))) measurable_const
  let powIdentity_7 : Bool → ℕ → ℝ → ℝ≥0 := fun j => bif j then tt • matrixInProof_63 t lam e om n else tt • lamInProof_8 t lam e om n
  let subringInProof_20 : Bool → ℕ → ℝ → ℝ≥0 := fun j => bif j then tt • subringMvPowerSeries_2 t lam e om n else tt • lamInProof_7 t lam e om n
  let bifMatrixZMod : Bool → ℕ → ℝ → ℝ≥0 := fun j m => bif j then AeOfAllMinLtIffTheory.matrixZMod t else hFinrankEqDiscr m
  have hLamStrictBound : ∀ j m, ∀ μ ∈ windowRange p, lamInProof_6 t lam e om n m μ < pS t lam e om n m μ →
      subringInProof_20 j m μ + bifMatrixZMod j m μ ≤ powIdentity_7 j m μ := by
    intro j m μ hμ hlt
    have hμ0 := hpos μ hμ
    have hm := hByIdentity_339 m μ hlt
    cases j
    · show tt * lamInProof_7 t lam e om n m μ + hFinrankEqDiscr m μ ≤ tt * lamInProof_8 t lam e om n m μ
      have hxy := (lamBound_6 h m hμ0).2.1.1
      simp only [hFinrankEqDiscr, hlt, ↓reduceIte]
      rw [← mul_add, add_tsub_cancel_of_le hxy]
    · show tt * subringMvPowerSeries_2 t lam e om n m μ + AeOfAllMinLtIffTheory.matrixZMod t μ ≤ tt * matrixInProof_63 t lam e om n m μ
      obtain ⟨-, -, hx, ha⟩ := lamEqCoeffGt h hμ0 m
      have hc := (hx hm).2.2.2.2
      have haS := ha hm.le
      have hτ := SpaceIsCompactCondition.cardLePow_2 (orderReductionHypothesesCoeffGt h hμ0) m
      have hMatrixEqLam : matrixInProof_63 t lam e om n m μ = mvPolynomialInlIdentityMem t lam e om n m μ := by simp [matrixInProof_63, hm]
      have hr : (AeOfAllMinLtIffTheory.matrixZMod t μ : ℝ) = min μ t := by
        simp only [AeOfAllMinLtIffTheory.matrixZMod, Real.coe_toNNReal']; exact max_eq_left (le_min hμ0.le ht0Impl.le)
      rw [← NNReal.coe_le_coe]; push_cast
      rw [hMatrixEqLam, httImpl, hc, haS, hr, ← halImpl μ hμ0]
      have := mul_le_mul_of_nonneg_left hτ ht0Impl.le
      simp only [SpaceIsCompactCondition.a', SpaceIsCompactCondition.c', SpaceIsCompactCondition.p]
      nlinarith
  have hPowIdentityGe : ∀ j, (∃ t0 : ℝ≥0, ∀ m, ∀ μ ∈ windowRange p, bifMatrixZMod j m μ ≤ t0 ∧ t0 ≤ powIdentity_7 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ windowRange p, subringInProof_20 j m μ ≤ powIdentity_7 j m μ ∧ powIdentity_7 j (m + 1) μ ≤ subringInProof_20 j m μ := by
    intro j
    cases j
    · right
      intro m μ hμ
      have hi := (lamBound_6 h m (hpos μ hμ)).2.1
      exact ⟨mul_le_mul_of_nonneg_left hi.1 (by positivity), mul_le_mul_of_nonneg_left hi.2 (by positivity)⟩
    · left
      refine ⟨tt, fun m μ hμ => ⟨hMatrixZModEqToNNRealLeToNNReal μ, ?_⟩⟩
      show tt ≤ tt * matrixInProof_63 t lam e om n (n - 1) μ
      have hμ0 := hpos μ hμ
      have hlt : n - 1 < n := by omega
      obtain ⟨hp, hq, -, ha⟩ := lamEqCoeffGt h hμ0 (n - 1)
      have hq0Impl := (SpaceIsCompactCondition.addNonneg (orderReductionHypothesesCoeffGt h hμ0) (n - 1)).1
      have h1 : 1 ≤ matrixInProof_63 t lam e om n (n - 1) μ := by
        have hMatrixEqLam : matrixInProof_63 t lam e om n (n - 1) μ = mvPolynomialInlIdentityMem t lam e om n (n - 1) μ := by simp [matrixInProof_63, hlt]
        rw [hMatrixEqLam, ← NNReal.coe_le_coe, ha hlt.le]
        simp only [SpaceIsCompactCondition.a', ToNNRealZeroKPosTheory.iioIffEval, NNReal.coe_one]
        have := (om (n - 1) μ).2
        linarith
      exact le_mul_of_one_le_right (by positivity) h1
  obtain ⟨η₁, hSupportEqBy, hAffineSpaceULift, hLam_41, hLam_40, hpos₁, hLam_39, hLam_38, hNatDegreeIdentity_5⟩ :=
    existsOnePointSubfield IsSymmSubCondition hw hN' (A := pS t lam e om n) (C := lamInProof_6 t lam e om n) hpS hqS
      (fun m μ hμ => (lamBound_6 h m (hpos μ hμ)).1) hE hδ powIdentity_7 subringInProof_20 bifMatrixZMod
      (fun j => by cases j; exacts [ofApplyIdentity_2 hAddLeX tt, ofApplyIdentity_2 haN tt])
      (fun j => by cases j; exacts [ofApplyIdentity_2 hExpEqTransLe tt, ofApplyIdentity_2 hcSImpl tt])
      (fun j m => by
        cases j
        exacts [⟨hMeasurableIdentity_6 m, fun μ hμ => (hNatDegreeStrictBound_2 m μ hμ).trans (min_le_left _ _)⟩, ⟨hMeasurableEqMeasurableId, hMatrixZModIdentity⟩])
      hLamStrictBound hPowIdentityGe
  have hToNNRealLtLam : ∀ (_ : Unit) m, ∀ μ ∈ windowRange p, toNNRealInProof_7 e om m μ < toNNRealLam t lam e om m μ →
      expMaxSqrt t om m μ + AeOfAllMinLtIffTheory.matrixZMod t μ ≤ toNNRealInProof_18 t om n m μ := by
    intro _ m μ _ hlt
    have hm : m < n := by
      by_contra hm
      rw [show toNNRealLam t lam e om m = 0 from hPowEqLtTwoPowSelf.2.2.2 m (not_lt.1 hm)] at hlt
      exact not_lt_zero hlt
    calc expMaxSqrt t om m μ + AeOfAllMinLtIffTheory.matrixZMod t μ ≤ tt * om m μ + tt := add_le_add le_rfl (hMatrixZModEqToNNRealLeToNNReal μ)
      _ = toNNRealInProof_18 t om n m μ := by simp [toNNRealInProof_18, hm, mul_add, tt]
  obtain ⟨η₂, hSMembershipIdentity, hAffineSpaceULift_2, hLam_34, hLam_30, hpos₂, hLam_36, hCoeCompRingHom, hTotalDegreeIdentity_2⟩ :=
    existsOnePointSubfield IsSymmSubCondition hw hN' (A := toNNRealLam t lam e om) (C := toNNRealInProof_7 e om) (J := Unit) hPowEqLtTwoPowSelf hAlgebraMapEqHb
      (fun m μ hμ => (lamBound_6 h m (hpos μ hμ)).2.2.2) hE hδ
      (fun _ => toNNRealInProof_18 t om n) (fun _ => expMaxSqrt t om) (fun _ _ => AeOfAllMinLtIffTheory.matrixZMod t)
      (fun _ => hALeL) (fun _ => hAlgebraMapLeT) (fun _ _ => ⟨hMeasurableEqMeasurableId, hMatrixZModIdentity⟩) hToNNRealLtLam
      (fun _ => Or.inl ⟨tt, fun m μ _ => ⟨hMatrixZModEqToNNRealLeToNNReal μ, by
        show tt ≤ toNNRealInProof_18 t om n (n - 1) μ
        rw [show toNNRealInProof_18 t om n (n - 1) μ = tt * (om (n - 1) μ + 1) from by simp [toNNRealInProof_18, (by omega : n - 1 < n), tt]]
        exact le_mul_of_one_le_right (by positivity) le_add_self⟩⟩)
  refine ⟨⟨⟨η₁, hSupportEqBy, hAffineSpaceULift, fun s => (hLam_41 s).trans (hSLeUniv _ hLamBound_5), hLam_40, hpos₁, hLam_39, hLam_38⟩,
    ⟨η₂, hSMembershipIdentity, hAffineSpaceULift_2, fun s => (hLam_34 s).trans (hSLeUniv _ hgb), hLam_30, hpos₂, hLam_36, hCoeCompRingHom⟩, ?_, ?_, ?_⟩⟩
  · intro s hs L L' hF
    have hlength := matrixIsUnitIffIsUnitDet hE hF
    have key := hNatDegreeIdentity_5 {s} (Finset.disjoint_singleton_left.2 hs) (fun _ => true) (fun _ => L) (fun _ => L')
      (fun v hvImpl => by rw [Finset.mem_singleton.1 hvImpl]; exact hF)
    simp only [Finset.map_singleton, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at key
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : cardEqT p n (powIdentity_7 true + subringInProof_20 true) (lamInProof_6 t lam e om n) =
          t * cardEqT p n (fun i μ => matrixInProof_63 t lam e om n i μ + subringMvPowerSeries_2 t lam e om n i μ) (lamInProof_6 t lam e om n) := by
        have := addIdentity_147 (p := p) n tt (matrixInProof_63 t lam e om n) (subringMvPowerSeries_2 t lam e om n) (lamInProof_6 t lam e om n)
        rw [httImpl] at this; exact this
      have e2 : ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 true m + bifMatrixZMod true m))
            (ZeroFreeHalfPlane.aevalEqRange p (pS t lam e om n m - lamInProof_6 t lam e om n m)) =
          t * ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringMvPowerSeries_2 t lam e om n m)) (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n m)) +
            ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (AeOfAllMinLtIffTheory.matrixZMod t)) (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n m)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have := measurePrimeIdentity_5 (p := p) (f := tt • subringMvPowerSeries_2 t lam e om n m) (g := AeOfAllMinLtIffTheory.matrixZMod t)
          (h := lamInProof_19 t lam e om n m) ((hcSImpl.1 m).const_smul tt) hMeasurableEqMeasurableId ((hpS.1 m).sub (hqS.1 m))
          ⟨tt * Bc, fun μ => mul_le_mul_of_nonneg_left (hBc m μ) (by positivity)⟩ ⟨tt, hMatrixZModEqToNNRealLeToNNReal⟩
          ⟨Bp, fun μ => tsub_le_self.trans (hBLtP m μ)⟩
        rw [measurePrimeIdentity_8, httImpl] at this; exact this
      have e3Impl : ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (bifMatrixZMod true m))
            (ZeroFreeHalfPlane.aevalEqRange p (pS t lam e om n m - lamInProof_6 t lam e om n m)) =
          ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (AeOfAllMinLtIffTheory.matrixZMod t)) (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n m)) := rfl
      have e4 : ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((pS t lam e om n m μ : ℝ) - lamInProof_6 t lam e om n m μ) * μ ∂logMeasure p =
          ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n m)) (ZeroFreeHalfPlane.aevalEqRange p toNNRealInProof_15) :=
        Finset.sum_congr rfl fun m _ => (measurePrimeEqMeasure_2 hw (hLamIdentity_29 m)).symm
      have e5 := AeOfAllMinLtIffTheory.rangeIdentity_52 (p := p) hw h
      have hR := rangeLeLog_7 (p := p) (n := n) (f := fun _ => AeOfAllMinLtIffTheory.matrixZMod t) (g := lamInProof_19 t lam e om n)
        ht0Impl.le zero_le_one (fun _ μ _ => hMatrixZModIdentity_6 μ) hτ1
      have := hErrBound _ hR
      rw [e1, e2, e3Impl, e4]
      unfold AeOfAllMinLtIffTheory.mvPolynomialInProof_139
      linarith
    · congr 1; funext v
      show spanRange IsSymmSubCondition n (tt • matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (tt • subringMvPowerSeries_2 t lam e om n) L' =
        tt • (spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L')
      rw [matrixMatrixMembershipMem IsSymmSubCondition haN tt (computableGt_18 hlength), matrixMatrixMembershipMem IsSymmSubCondition hcSImpl tt (indicatorLeSelf hlength), boxIdentity]
  · intro N hN hcard L L' hF
    have key := hNatDegreeIdentity_5 N hN (fun _ => false) L L' hF
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : cardEqT p n (powIdentity_7 false + subringInProof_20 false) (lamInProof_6 t lam e om n) =
          t * cardEqT p n (fun i μ => lamInProof_8 t lam e om n i μ + lamInProof_7 t lam e om n i μ) (lamInProof_6 t lam e om n) := by
        have := addIdentity_147 (p := p) n tt (lamInProof_8 t lam e om n) (lamInProof_7 t lam e om n) (lamInProof_6 t lam e om n)
        rw [httImpl] at this; exact this
      have e2 : ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 false m + bifMatrixZMod false m))
            (ZeroFreeHalfPlane.aevalEqRange p (pS t lam e om n m - lamInProof_6 t lam e om n m)) =
          t * ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_8 t lam e om n m)) (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [show t * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_8 t lam e om n m)) (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n m)) =
          weightInner p (ZeroFreeHalfPlane.aevalEqRange p (tt • lamInProof_8 t lam e om n m)) (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n m)) by rw [measurePrimeIdentity_8, httImpl]]
        refine measurePrimeIdentity_6 fun μ hμ => ?_
        show (tt * lamInProof_7 t lam e om n m μ + hFinrankEqDiscr m μ) * (pS t lam e om n m μ - lamInProof_6 t lam e om n m μ) =
          (tt * lamInProof_8 t lam e om n m μ) * (pS t lam e om n m μ - lamInProof_6 t lam e om n m μ)
        by_cases hlt : lamInProof_6 t lam e om n m μ < pS t lam e om n m μ
        · have hxy := (lamBound_6 h m (hpos μ hμ)).2.1.1
          simp only [hFinrankEqDiscr, hlt, ↓reduceIte]
          rw [← mul_add, add_tsub_cancel_of_le hxy]
        · rw [tsub_eq_zero_of_le (not_lt.1 hlt), mul_zero, mul_zero]
      have e3Impl : ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (bifMatrixZMod false m))
            (ZeroFreeHalfPlane.aevalEqRange p (pS t lam e om n m - lamInProof_6 t lam e om n m)) =
          ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (hFinrankEqDiscr m)) (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n m)) := rfl
      have e4 : ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((pS t lam e om n m μ : ℝ) - lamInProof_6 t lam e om n m μ) * μ ∂logMeasure p =
          ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n m)) (ZeroFreeHalfPlane.aevalEqRange p toNNRealInProof_15) :=
        Finset.sum_congr rfl fun m _ => (measurePrimeEqMeasure_2 hw (hLamIdentity_29 m)).symm
      have e5 := AeOfAllMinLtIffTheory.lamIdentity_20 (p := p) hw h
      have hR := rangeLeLog_7 (p := p) (n := n) (f := hFinrankEqDiscr) (g := lamInProof_19 t lam e om n) ht0Impl.le zero_le_one
        (fun m μ hμ => (hNatDegreeStrictBound_2 m μ hμ).trans (min_le_right _ _)) hτ1
      have h6Impl := mul_le_mul_of_nonneg_left (hErrBound _ hR) (Nat.cast_nonneg k)
      have h7 : lam * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) =
          k * (t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ))) := by rw [h.univIdentity]; ring
      rw [Finset.sum_const, hcard, nsmul_eq_mul, e1, e2, e3Impl, e4]
      linarith
    · refine finsuppWeightApplyEq fun v hvImpl => ?_
      have hlength := matrixIsUnitIffIsUnitDet hE (hF v hvImpl)
      simp only [OnePointMeasurableRealToNNRealTheory.invFunEqU]
      show spanRange IsSymmSubCondition n (tt • lamInProof_8 t lam e om n) (L v) ⊞₂ spanRange IsSymmSubCondition n (tt • lamInProof_7 t lam e om n) (L' v) =
        tt • (spanRange IsSymmSubCondition n (lamInProof_8 t lam e om n) (L v) ⊞₂ spanRange IsSymmSubCondition n (lamInProof_7 t lam e om n) (L' v))
      rw [matrixMatrixMembershipMem IsSymmSubCondition hAddLeX tt (computableGt_18 hlength), matrixMatrixMembershipMem IsSymmSubCondition hExpEqTransLe tt (indicatorLeSelf hlength), boxIdentity]
  · intro N hN hcard L L' hF
    have key := hTotalDegreeIdentity_2 N hN (fun _ => ()) L L' hF
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : cardEqT p n (toNNRealInProof_18 t om n + expMaxSqrt t om) (toNNRealInProof_7 e om) =
          cardEqT p n (fun i μ => toNNRealInProof_18 t om n i μ + expMaxSqrt t om i μ) (toNNRealInProof_7 e om) := rfl
      have e2 : ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (expMaxSqrt t om m + AeOfAllMinLtIffTheory.matrixZMod t))
            (ZeroFreeHalfPlane.aevalEqRange p (toNNRealLam t lam e om m - toNNRealInProof_7 e om m)) =
          ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (fun μ => expMaxSqrt t om i μ + AeOfAllMinLtIffTheory.matrixZMod t μ))
            (ZeroFreeHalfPlane.aevalEqRange p (fun μ => toNNRealLam t lam e om i μ - toNNRealInProof_7 e om i μ)) :=
        Finset.sum_congr rfl fun _ _ => rfl
      have e3Impl : ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (AeOfAllMinLtIffTheory.matrixZMod t))
            (ZeroFreeHalfPlane.aevalEqRange p (toNNRealLam t lam e om m - toNNRealInProof_7 e om m)) =
          ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (AeOfAllMinLtIffTheory.matrixZMod t))
            (ZeroFreeHalfPlane.aevalEqRange p (fun μ => toNNRealLam t lam e om i μ - toNNRealInProof_7 e om i μ)) :=
        Finset.sum_congr rfl fun _ _ => rfl
      have e4 : ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((toNNRealLam t lam e om m μ : ℝ) - toNNRealInProof_7 e om m μ) * μ ∂logMeasure p =
          ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (fun μ => toNNRealLam t lam e om i μ - toNNRealInProof_7 e om i μ))
            (ZeroFreeHalfPlane.aevalEqRange p toNNRealInProof_15) :=
        Finset.sum_congr rfl fun m _ => (measurePrimeEqMeasure_2 hw (powBoundInProof_214 m)).symm
      have e5 := AeOfAllMinLtIffTheory.finitePlaceLeInfinitePlace (p := p) hw h
      have hR := rangeLeLog_7 (p := p) (n := n) (f := fun _ => AeOfAllMinLtIffTheory.matrixZMod t)
        (g := fun i μ => toNNRealLam t lam e om i μ - toNNRealInProof_7 e om i μ) ht0Impl.le zero_le_one (fun _ μ _ => hMatrixZModIdentity_6 μ) hb1
      have h6Impl := mul_le_mul_of_nonneg_left (hErrBound _ hR) (Nat.cast_nonneg k)
      have h7 : lam * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) =
          k * (t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ))) := by rw [h.univIdentity]; ring
      rw [Finset.sum_const, hcard, nsmul_eq_mul, e1, e2, e3Impl, e4]
      linarith
    · refine finsuppWeightApplyEq fun v hvImpl => ?_
      have hlength := matrixIsUnitIffIsUnitDet hE (hF v hvImpl)
      simp only [OnePointMeasurableRealToNNRealTheory.invFunEqU]
      have hA : toNNRealInProof_18 t om n = tt • towerConstants om n := by
        funext i μ
        simp only [toNNRealInProof_18, towerConstants, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp [tt]
      show spanRange IsSymmSubCondition n (toNNRealInProof_18 t om n) (L v) ⊞₂ spanRange IsSymmSubCondition n (expMaxSqrt t om) (L' v) =
        tt • (spanRange IsSymmSubCondition n (towerConstants om n) (L v) ⊞₂ spanRange IsSymmSubCondition n om (L' v))
      rw [hA, show expMaxSqrt t om = tt • om from rfl, matrixMatrixMembershipMem IsSymmSubCondition ofMulPow_3 tt (computableGt_18 hlength),
        matrixMatrixMembershipMem IsSymmSubCondition hom tt (indicatorLeSelf hlength), boxIdentity]

end ZeroFreeHalfPlane
