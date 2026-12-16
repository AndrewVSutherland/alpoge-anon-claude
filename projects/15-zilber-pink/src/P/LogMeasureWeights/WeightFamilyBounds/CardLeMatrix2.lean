module
public import P.LogMeasureWeights.WeightFamilyBounds.CardLeMatrix
public import P.PrimeDigitModels.WeightApproximation.HUIoo

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime]

theorem isOpenInProof_10 (hW : IooCondition) : IsOpen (windowRange p) := by
  rw [hW.1 p]
  exact isOpen_Ioo

theorem isOpenStrictBound_3 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ V, IsOpen V ∧ U ⊆ V ∧ V ⊆ windowRange p ∧ (logMeasure p).real (V \ U) < ρ := by
  haveI := ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure (p := p)
  obtain ⟨V₀, hMeasurableSet_6, locInl, -, hlt⟩ :=
    hU.exists_isOpen_diff_lt (μ := logMeasure p) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hρ).ne'
  refine ⟨V₀ ∩ windowRange p, locInl.inter (isOpenInProof_10 hW), fun x hx => ⟨hMeasurableSet_6 hx, hUI hx⟩, Set.inter_subset_right, ?_⟩
  have hle : logMeasure p ((V₀ ∩ windowRange p) \ U) ≤ logMeasure p (V₀ \ U) :=
    measure_mono (Set.diff_subset_diff_left Set.inter_subset_left)
  exact ENNReal.toReal_lt_of_lt_ofReal (hle.trans_lt hlt)

theorem gamLeMeasure (hW : IooCondition) {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (ratFunc_84 : V ⊆ windowRange p) :
    hasSumGtSum p (gam V) (gam U) ≤ (p : ℝ) ^ 2 * (logMeasure p).real (V \ U) ∧
      hasSumGtSum p (gam U) (gam V) ≤ (p : ℝ) ^ 2 * (logMeasure p).real (V \ U) := by
  haveI := ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure (p := p)
  have hptImpl : ∀ μ, ((gam V μ : ℝ) - gam U μ) ^ 2 ≤ (V \ U).indicator (fun _ => (p : ℝ) ^ 2) μ := by
    intro μ
    by_cases hμU : μ ∈ U
    · have hSubmoduleSpan := hUV hμU
      rw [Set.indicator_of_notMem fun h => h.2 hμU]
      unfold gam
      rw [Set.indicator_of_mem hμU, Set.indicator_of_mem hSubmoduleSpan]
      simp
    · by_cases hSubmoduleSpan : μ ∈ V
      · rw [Set.indicator_of_mem (show μ ∈ V \ U from ⟨hSubmoduleSpan, hμU⟩)]
        unfold gam
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_mem hSubmoduleSpan]
        have h1 := oneStrictBound hW (ratFunc_84 hSubmoduleSpan)
        rw [Real.coe_toNNReal _ (by linarith [h1.1])]
        simp only [NNReal.coe_zero, sub_zero]
        nlinarith [h1.1, h1.2]
      · rw [Set.indicator_of_notMem fun h => hSubmoduleSpan h.1]
        unfold gam
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_notMem hSubmoduleSpan]
        simp
  have hint : Integrable ((V \ U).indicator fun _ => (p : ℝ) ^ 2) (logMeasure p) :=
    (integrable_const _).indicator (hV.diff hU)
  have hvalImpl : ∫ μ, (V \ U).indicator (fun _ => (p : ℝ) ^ 2) μ ∂logMeasure p = (p : ℝ) ^ 2 * (logMeasure p).real (V \ U) := by
    rw [integral_indicator_const _ (hV.diff hU), smul_eq_mul, mul_comm]
  constructor
  · unfold hasSumGtSum
    rw [← hvalImpl]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall hptImpl)
  · unfold hasSumGtSum
    rw [← hvalImpl]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall fun μ => ?_)
    show ((gam U μ : ℝ) - gam V μ) ^ 2 ≤ _
    rw [show ((gam U μ : ℝ) - gam V μ) ^ 2 = ((gam V μ : ℝ) - gam U μ) ^ 2 by ring]
    exact hptImpl μ

theorem cardBound_226 {N : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N.card) :
    (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h1 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [← NNReal.coe_le_coe, NNReal.coe_sub h1]
  have hk3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) hk3
  push_cast
  linarith

variable {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} {m : ℕ} {U : Set ℝ}

theorem gamEqCard_3 (hW : IooCondition) {V : Set ℝ} (hV : IsOpen V) (ratFunc_84 : V ⊆ windowRange p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    fibZMod p N (coneInProof_17 S n m (gam V) E₁ E₂) s = (N.card : ℝ≥0) • coneInProof_18 S n m (N.card : ℝ≥0)⁻¹ (gam V) E₁ E₂ s := by
  have hε := cardBound_226 hk
  have hSubMemPow : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  refine IncludeFinTwoArrowEquivTheory.uEqW ?_ (cardLeMatrix_7 S hW hV ratFunc_84 hm hk hE s)
  have hupImpl := gamLeCard S hW hV.measurableSet ratFunc_84 hm hk hE s
  rw [← gamIdentity_15 S V hSubMemPow s, gamEqMeasurePrime S hW hV.measurableSet ratFunc_84 hm hε hE (N.card : ℝ≥0) s]
  refine hupImpl.trans (le_of_eq ?_)
  have hk0Impl : (N.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
    exact this.ne'
  rw [NNReal.coe_sub hSubMemPow]
  push_cast
  field_simp
  ring

theorem cardLeMatrix_2 (hW : IooCondition) (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    radius ((N.card : ℝ≥0) • labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 ≤
      conePairing (fibZMod p N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) s)
        ((N.card : ℝ≥0) • labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) := by
  have hε := cardBound_226 hk
  have hSubMemPow : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  have hk0Impl : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have hMemOfMemNhdsWithinIdentity := measurableConditionGam_3 hW hU hUI
  have key : fibZMod p N (coneInProof_17 S n m (gam U) E₁ E₂) s =
      (N.card : ℝ≥0) • coneInProof_18 S n m (N.card : ℝ≥0)⁻¹ (gam U) E₁ E₂ s := by
    refine eq_of_forall_dist_le fun δ hδ => ?_
    set ρ : ℝ := (δ / (2 * N.card)) ^ 2 / (2 * m + 2) with hMaxSqrtEqMax
    have hρ : 0 < ρ := by positivity
    have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have := (Fact.out : p.Prime).pos
      positivity
    obtain ⟨V, hVo, hUV, ratFunc_84, hMonotoneEqMono⟩ := isOpenStrictBound_3 hW hU hUI (div_pos hρ hp0)
    obtain ⟨hMeasurableSet_4, hMeasurableSet_5⟩ := gamLeMeasure hW hU hVo.measurableSet hUV ratFunc_84
    have finsuppSingle_53 : (p : ℝ) ^ 2 * (logMeasure p).real (V \ U) ≤ ρ := by
      rw [lt_div_iff₀ hp0] at hMonotoneEqMono
      linarith
    have gVImpl := measurableConditionGam_3 hW hVo.measurableSet ratFunc_84
    have hb : 0 ≤ δ / (2 * N.card) := by positivity
    have boundedDegree_142 : (2 * m + 2) * ρ = (δ / (2 * N.card)) ^ 2 := by
      rw [hMaxSqrtEqMax]
      field_simp
    have hlab : ∀ v, dist (coneInProof_17 S n m (gam U) E₁ E₂ v) (coneInProof_17 S n m (gam V) E₁ E₂ v) ≤ δ / (2 * N.card) := by
      intro v
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [distEqAdd_3 S hMemOfMemNhdsWithinIdentity gVImpl hm hE v, ← boundedDegree_142]
      have h0 : 0 ≤ hasSumGtSum p (gam U) (gam V) := integral_nonneg fun _ => sq_nonneg _
      nlinarith [hMeasurableSet_5, finsuppSingle_53]
    have hTargetEqMapSource : dist (coneInProof_18 S n m (N.card : ℝ≥0)⁻¹ (gam V) E₁ E₂ s)
        (coneInProof_18 S n m (N.card : ℝ≥0)⁻¹ (gam U) E₁ E₂ s) ≤ δ / (2 * N.card) := by
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [distEqPow_4 S gVImpl hMemOfMemNhdsWithinIdentity hm hSubMemPow hE s, ← boundedDegree_142]
      have h0 : 0 ≤ hasSumGtSum p (gam V) (gam U) := integral_nonneg fun _ => sq_nonneg _
      have e1 : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast tsub_le_self
        nlinarith [NNReal.coe_nonneg (1 - (N.card : ℝ≥0)⁻¹)]
      have e2 : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hSubMemPow
        nlinarith [NNReal.coe_nonneg (N.card : ℝ≥0)⁻¹]
      nlinarith [hMeasurableSet_4, finsuppSingle_53]
    calc dist (fibZMod p N (coneInProof_17 S n m (gam U) E₁ E₂) s)
          ((N.card : ℝ≥0) • coneInProof_18 S n m (N.card : ℝ≥0)⁻¹ (gam U) E₁ E₂ s)
        ≤ dist (fibZMod p N (coneInProof_17 S n m (gam U) E₁ E₂) s) (fibZMod p N (coneInProof_17 S n m (gam V) E₁ E₂) s) +
            dist (fibZMod p N (coneInProof_17 S n m (gam V) E₁ E₂) s)
              ((N.card : ℝ≥0) • coneInProof_18 S n m (N.card : ℝ≥0)⁻¹ (gam U) E₁ E₂ s) := dist_triangle _ _ _
      _ ≤ ∑ _v ∈ N, δ / (2 * N.card) + (N.card : ℝ≥0) * (δ / (2 * N.card)) := by
          refine add_le_add ((OnePointMeasurableRealToNNRealTheory.distBound_33 N s).trans (Finset.sum_le_sum fun v _ => hlab v)) ?_
          rw [gamEqCard_3 S hW hVo ratFunc_84 hm hk hE s, RadialMetricAction.distIdentity]
          exact mul_le_mul_of_nonneg_left hTargetEqMapSource (NNReal.coe_nonneg _)
      _ = δ := by
          rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_natCast]
          field_simp
          ring
  rw [← gamIdentity_15 S U hSubMemPow s] at key
  have keyImpl : fibZMod p N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) s =
      (N.card : ℝ≥0) • labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := key
  rw [keyImpl, matrixEqPow]

end ZeroFreeHalfPlane.Cone
