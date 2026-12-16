module
public import P.GaloisPrimeEstimates.DigitExpansions.Submodule
public import P.LogMeasureWeights.InterlacedWeightRecursion.OrderReductionHypotheses
public import P.LogMeasureWeights.InterlacedWeightRecursion.RangeIdentity
public import P.LogMeasureWeights.InterlacedWeightRecursion.MinEqLeftLe
public import P.LogMeasureWeights.InterlacedWeightRecursion.SubmoduleZModCondition
public import P.LogMeasureWeights.InterlacedWeightRecursion.LeSupMemUnivLe
public import P.LogMeasureWeights.InterlacedWeightRecursion.MeasurableGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.ToNNRealZeroKPosTheory
open SpaceIsCompactCondition ZeroFreeHalfPlane.IooEqEmptyMeasurableSetLtTheory

def coeffGt (t μ : ℝ) : ℝ := minMax t μ

def primrecGtUnpair_2 (lam μ : ℝ) : ℝ := maxLam lam μ

def iioIffEval (om : ℕ → ℝ → ℝ≥0) (μ : ℝ) : ℕ → ℝ := fun j => (om j μ : ℝ)

def mulEqDiagonal (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if 0 < μ then (f e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) i).toNNReal else 0

def pS (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  mulEqDiagonal (fun e al primrecGtUnpair_2 ω => SpaceIsCompactCondition.p e al primrecGtUnpair_2 ω n) t lam e om

def lamInProof_6 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  mulEqDiagonal (fun e al primrecGtUnpair_2 ω => SpaceIsCompactCondition.q e al primrecGtUnpair_2 ω n) t lam e om

def lamInProof_8 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  mulEqDiagonal (fun e al primrecGtUnpair_2 ω => SpaceIsCompactCondition.minInProof e al primrecGtUnpair_2 ω n) t lam e om

def lamInProof_7 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  mulEqDiagonal (fun e al primrecGtUnpair_2 ω => SpaceIsCompactCondition.toNNRealInProof_9 e al primrecGtUnpair_2 ω n) t lam e om

def lamInProof_10 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  mulEqDiagonal (fun e al primrecGtUnpair_2 ω i => if i < n then SpaceIsCompactCondition.minInProof_2 e al primrecGtUnpair_2 ω n i - 1 / 2 else 0) t lam e om

def lamInProof_11 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  mulEqDiagonal (fun e al primrecGtUnpair_2 ω i => if i < n then SpaceIsCompactCondition.spanUniv_5 e al primrecGtUnpair_2 ω n i - 1 / 2 else 0) t lam e om

def mvPolynomialInlIdentityMem (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  mulEqDiagonal (fun e al primrecGtUnpair_2 ω i => if i ≤ n then SpaceIsCompactCondition.a' e al primrecGtUnpair_2 ω n i else 0) t lam e om

def subringMvPowerSeries_2 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  mulEqDiagonal (fun e al primrecGtUnpair_2 ω i => if i < n then SpaceIsCompactCondition.c' e al primrecGtUnpair_2 ω n i else 0) t lam e om

structure LamValuePosKPosLamData (t lam e S : ℝ) (k i₀ n : ℕ) (om : ℕ → ℝ → ℝ≥0) : Prop where
  valuePos_5 : 0 < t
  k_pos : 1 ≤ k
  univIdentity : lam = k * t
  valuePos : 0 < e
  addLeLog : e ≤ 1 / 4
  hNBound : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n
  of_applyInProof : MeasurableCondition i₀ om
  subringIdentityLeLam : ∀ i μ, (om i μ : ℝ) ≤ S
  hMaxBound : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (minMaxMaxLam t lam μ) 0

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private lemma measurableGt_17 (h : LamValuePosKPosLamData t lam e S k i₀ n om) :
    (Measurable fun μ => coeffGt t μ) ∧ (Measurable fun μ => primrecGtUnpair_2 lam μ) ∧
      ∀ i, Measurable fun μ => iioIffEval om μ i :=
  ⟨measurable_const.min ((measurable_id'.max measurable_const).div_const t),
    (measurable_id'.max measurable_const).div_const lam, fun i => (h.of_applyInProof.1 i).coe_nnreal_real⟩

private lemma measurableConditionLam_3 (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (N : ℕ)
    (B : ℝ) (hm : ∀ i, Measurable fun μ => f e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) i)
    (hB : ∀ i μ, 0 < μ → f e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) i ≤ B)
    (hmono : ∀ i μ, 0 < μ → f e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) (i + 1) ≤
      max (f e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) i) 0)
    (hz : ∀ i μ, 0 < μ → N ≤ i → f e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) i ≤ 0) :
    MeasurableCondition N (mulEqDiagonal f t lam e om) := by
  refine ⟨fun i => ?_, ⟨B.toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (hm i).real_toNNReal
      measurable_const
  · unfold mulEqDiagonal
    split_ifs with hμ
    · exact Real.toNNReal_le_toNNReal (hB i μ hμ)
    · exact bot_le
  · unfold mulEqDiagonal
    split_ifs with hμ
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal', Real.coe_toNNReal']
      exact max_le (hmono i μ hμ) (le_max_right _ _)
    · exact le_rfl
  · funext μ
    simp only [mulEqDiagonal, Pi.zero_apply]
    split_ifs with hμ
    · exact Real.toNNReal_of_nonpos (hz i μ hμ hi)
    · rfl

private lemma lamEqMax (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) {μ : ℝ}
    (hμ : 0 < μ) : (mulEqDiagonal f t lam e om i μ : ℝ) = max (f e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) i) 0 := by
  simp only [mulEqDiagonal, if_pos hμ, Real.coe_toNNReal']

private lemma lamLeB (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ B : ℝ)
    (hB0 : 0 ≤ B) (hB : 0 < μ → f e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) i ≤ B) :
    (mulEqDiagonal f t lam e om i μ : ℝ) ≤ B := by
  unfold mulEqDiagonal
  split_ifs with hμ
  · rw [Real.coe_toNNReal']
    exact max_le (hB hμ) hB0
  · simpa using hB0

private lemma lamStrictBound (h : LamValuePosKPosLamData t lam e S k i₀ n om) : 0 < lam := by
  have ht := h.valuePos_5
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  rw [h.univIdentity]
  nlinarith

private lemma lamLeOne_2 (h : LamValuePosKPosLamData t lam e S k i₀ n om) (μ : ℝ) : minMaxMaxLam t lam μ ≤ 1 := by
  have h1 : minMax t μ ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ maxLam lam μ := div_nonneg (le_max_right _ _) (lamStrictBound h).le
  unfold minMaxMaxLam
  linarith

theorem orderReductionHypothesesCoeffGt (h : LamValuePosKPosLamData t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    SpaceIsCompactCondition.OrderReductionHypotheses e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n i₀ := by
  have ht := h.valuePos_5
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have hlam : 0 < lam := by rw [h.univIdentity]; nlinarith
  refine ⟨h.valuePos, h.addLeLog, ?_, min_le_left _ _, ?_, fun i => (om i μ).2, ?_, fun i hi => ?_,
    fun i => h.hMaxBound i μ, h.hNBound⟩
  · exact le_min zero_le_one (div_nonneg (le_max_right _ _) ht.le)
  · exact div_pos (lt_max_of_lt_left hμ) hlam
  · exact antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.of_applyInProof.2.2.1 i μ)
  · simp [iioIffEval, h.of_applyInProof.2.2.2 i hi]

theorem lamEqCoeffGt (h : LamValuePosKPosLamData t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (pS t lam e om n i μ : ℝ) = SpaceIsCompactCondition.p e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n i ∧
    (lamInProof_6 t lam e om n i μ : ℝ) = SpaceIsCompactCondition.q e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n i ∧
    (i < n → (lamInProof_8 t lam e om n i μ : ℝ) = SpaceIsCompactCondition.minInProof e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n i ∧
      (lamInProof_7 t lam e om n i μ : ℝ) = SpaceIsCompactCondition.toNNRealInProof_9 e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n i ∧
      (lamInProof_10 t lam e om n i μ : ℝ) = SpaceIsCompactCondition.minInProof_2 e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n i - 1 / 2 ∧
      (lamInProof_11 t lam e om n i μ : ℝ) = SpaceIsCompactCondition.spanUniv_5 e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n i - 1 / 2 ∧
      (subringMvPowerSeries_2 t lam e om n i μ : ℝ) = SpaceIsCompactCondition.c' e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n i) ∧
    (i ≤ n → (mvPolynomialInlIdentityMem t lam e om n i μ : ℝ) = SpaceIsCompactCondition.a' e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n i) := by
  have H := orderReductionHypothesesCoeffGt h hμ
  obtain ⟨hq0Impl, hqp, -, -⟩ := SpaceIsCompactCondition.addNonneg H i
  have hw := H.hValueNonneg_9 i
  simp only [pS, lamInProof_6, lamInProof_8, lamInProof_7, lamInProof_10, lamInProof_11, subringMvPowerSeries_2, mvPolynomialInlIdentityMem, lamEqMax _ _ _ _ _ _ hμ]
  refine ⟨max_eq_left (by linarith), max_eq_left hq0Impl, fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨hX, hY, -, -⟩ := SpaceIsCompactCondition.addBound_57 H i hi
    obtain ⟨hAddLeX, hExpEqTransLe⟩ := SpaceIsCompactCondition.maxIdentity_5 H i hi
    simp only [if_pos hi]
    refine ⟨max_eq_left ?_, max_eq_left ?_, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left ?_⟩
    · rw [← hAddLeX]
      exact le_max_right _ _
    · rw [← hExpEqTransLe]
      exact le_max_right _ _
    · unfold SpaceIsCompactCondition.c'
      linarith
  · simp only [if_pos hi]
    refine max_eq_left ?_
    unfold SpaceIsCompactCondition.a'
    linarith

theorem measurableConditionLam (h : LamValuePosKPosLamData t lam e S k i₀ n om) :
    MeasurableCondition n (pS t lam e om n) ∧ MeasurableCondition n (lamInProof_6 t lam e om n) ∧ MeasurableCondition n (lamInProof_8 t lam e om n) ∧
      MeasurableCondition n (lamInProof_7 t lam e om n) := by
  obtain ⟨hA, hP, hW⟩ := measurableGt_17 h
  have hS : ∀ μ i, iioIffEval om μ i ≤ S := fun μ i => h.subringIdentityLeLam i μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine measurableConditionLam_3 (fun e al primrecGtUnpair_2 ω => SpaceIsCompactCondition.p e al primrecGtUnpair_2 ω n) t lam e om n (S + 1 + n)
      (fun i => measurableGt_11 hA hP hW i) (fun i μ hμ => ?_)
      (fun i μ hμ => le_max_of_le_left (addBound_153 (orderReductionHypothesesCoeffGt h hμ) i))
      (fun i μ hμ hi => (valueEqZero_224 (orderReductionHypothesesCoeffGt h hμ) hi).le)
    exact (SpaceIsCompactCondition.addNonneg (orderReductionHypothesesCoeffGt h hμ) i).2.2.1.trans (addBound_186 (orderReductionHypothesesCoeffGt h hμ) (hS μ))
  · refine measurableConditionLam_3 (fun e al primrecGtUnpair_2 ω => SpaceIsCompactCondition.q e al primrecGtUnpair_2 ω n) t lam e om n (S + 1 + n)
      (fun i => measurableGt_7 hA hP hW i) (fun i μ hμ => ?_)
      (fun i μ hμ => le_max_of_le_left (addBound_130 (orderReductionHypothesesCoeffGt h hμ) i))
      (fun i μ hμ hi => (valueEqZero_59 (orderReductionHypothesesCoeffGt h hμ) hi).le)
    exact ((SpaceIsCompactCondition.addNonneg (orderReductionHypothesesCoeffGt h hμ) i).2.1.trans (SpaceIsCompactCondition.addNonneg (orderReductionHypothesesCoeffGt h hμ) i).2.2.1).trans
      (addBound_186 (orderReductionHypothesesCoeffGt h hμ) (hS μ))
  · exact measurableConditionLam_3 (fun e al primrecGtUnpair_2 ω => SpaceIsCompactCondition.minInProof e al primrecGtUnpair_2 ω n) t lam e om n (S + 1 + n)
      (fun i => measurableGt_8 hA hP hW i) (fun i μ hμ => addBound_169 (orderReductionHypothesesCoeffGt h hμ) (hS μ) i)
      (fun i μ hμ => addLeMax_7 (orderReductionHypothesesCoeffGt h hμ) i) (fun i μ hμ hi => (valueEqZero_254 (orderReductionHypothesesCoeffGt h hμ) hi).le)
  · exact measurableConditionLam_3 (fun e al primrecGtUnpair_2 ω => SpaceIsCompactCondition.toNNRealInProof_9 e al primrecGtUnpair_2 ω n) t lam e om n (S + 1 + n)
      (fun i => measurableGt_3 hA hP hW i) (fun i μ hμ => addBound_201 (orderReductionHypothesesCoeffGt h hμ) (hS μ) i)
      (fun i μ hμ => addLeMax_13 (orderReductionHypothesesCoeffGt h hμ) i) (fun i μ hμ hi => (valueEqZero_235 (orderReductionHypothesesCoeffGt h hμ) hi).le)

theorem measurableConditionLam_2 (h : LamValuePosKPosLamData t lam e S k i₀ n om) :
    MeasurableCondition n (lamInProof_10 t lam e om n) ∧ MeasurableCondition n (lamInProof_11 t lam e om n) ∧ MeasurableCondition n (subringMvPowerSeries_2 t lam e om n) ∧
      MeasurableCondition (n + 1) (mvPolynomialInlIdentityMem t lam e om n) := by
  obtain ⟨hA, hP, hW⟩ := measurableGt_17 h
  have hS : ∀ μ i, iioIffEval om μ i ≤ S := fun μ i => h.subringIdentityLeLam i μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine measurableConditionLam_3 (fun e al primrecGtUnpair_2 ω i => if i < n then SpaceIsCompactCondition.minInProof_2 e al primrecGtUnpair_2 ω n i - 1 / 2 else 0) t lam e om n
      (S + 1 + n)
      (fun i => Measurable.ite (MeasurableSet.const _) ((measurableGt_9 hA hP hW i).sub_const _) measurable_const)
      (fun i μ hμ => subLeAdd_6 (orderReductionHypothesesCoeffGt h hμ) (hS μ) i) (fun i μ hμ => addLeMax_11 (orderReductionHypothesesCoeffGt h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine measurableConditionLam_3 (fun e al primrecGtUnpair_2 ω i => if i < n then SpaceIsCompactCondition.spanUniv_5 e al primrecGtUnpair_2 ω n i - 1 / 2 else 0) t lam e om n
      (S + 1 + n)
      (fun i => Measurable.ite (MeasurableSet.const _) ((measurableGt_10 hA hP hW i).sub_const _) measurable_const)
      (fun i μ hμ => subLeAdd_5 (orderReductionHypothesesCoeffGt h hμ) (hS μ) i) (fun i μ hμ => addLeMax_10 (orderReductionHypothesesCoeffGt h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine measurableConditionLam_3 (fun e al primrecGtUnpair_2 ω i => if i < n then SpaceIsCompactCondition.c' e al primrecGtUnpair_2 ω n i else 0) t lam e om n
      (S + 1 + n) (fun i => Measurable.ite (MeasurableSet.const _) (measurableGt_4 hA hP hW i) measurable_const)
      (fun i μ hμ => addBound_15 (orderReductionHypothesesCoeffGt h hμ) (hS μ) i) (fun i μ hμ => addEqMvPolynomial (orderReductionHypothesesCoeffGt h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine measurableConditionLam_3 (fun e al primrecGtUnpair_2 ω i => if i ≤ n then SpaceIsCompactCondition.a' e al primrecGtUnpair_2 ω n i else 0) t lam e om (n + 1)
      (S + 1 + n) (fun i => Measurable.ite (MeasurableSet.const _) (measurableGt_6 hA hP hW i) measurable_const)
      (fun i μ hμ => leSupMemUnivLe (orderReductionHypothesesCoeffGt h hμ) (hS μ) i) (fun i μ hμ => addLeMax_12 (orderReductionHypothesesCoeffGt h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i ≤ n by omega), le_refl]

theorem measurableConditionToNNReal (h : LamValuePosKPosLamData t lam e S k i₀ n om) :
    MeasurableCondition n (ZeroFreeHalfPlane.toNNRealInProof_2 (minMaxMaxLam t lam) e om) ∧ MeasurableCondition n (ZeroFreeHalfPlane.toNNRealInProof_3 e om) := by
  obtain ⟨hA, hP, hW⟩ := measurableGt_17 h
  have he := h.valuePos
  have hn : i₀ + 3 ≤ n := addLeN_2 (orderReductionHypothesesCoeffGt h one_pos)
  have hanti : ∀ μ, Antitone (iioIffEval om μ) := fun μ =>
    antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.of_applyInProof.2.2.1 i μ)
  have hz : ∀ μ i, i₀ ≤ i → iioIffEval om μ i = 0 := fun μ i hi => by simp [iioIffEval, h.of_applyInProof.2.2.2 i hi]
  have hS : ∀ μ i, iioIffEval om μ i ≤ S := fun μ i => h.subringIdentityLeLam i μ
  refine ⟨⟨fun i => (measurableGt_5 hA hP hW i).real_toNNReal, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi => ?_⟩, ⟨fun i => ?_, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩⟩
  · exact Real.toNNReal_le_toNNReal (toNNRealLeAdd _ (lamLeOne_2 h μ) he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (toNNRealBound_5 _ (hanti μ) i)
  · funext μ
    simp only [ZeroFreeHalfPlane.toNNRealInProof_2, Pi.zero_apply]
    rw [toNNRealEqZero (w := fun j => (om j μ : ℝ)) _ he (hz μ) hn hi, Real.toNNReal_zero]
  · unfold ZeroFreeHalfPlane.toNNRealInProof_3 MaxLeMaxAntitoneTheory.toNNRealInProof_3
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const |>.real_toNNReal
  · exact Real.toNNReal_le_toNNReal (toNNRealLeAdd_2 he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (toNNRealBound_3 (hanti μ) i)
  · funext μ
    simp only [ZeroFreeHalfPlane.toNNRealInProof_3, Pi.zero_apply]
    rw [toNNRealEqZero_2 (w := fun j => (om j μ : ℝ)) he (hz μ) hn hi, Real.toNNReal_zero]

theorem toNNRealEqCoeffGt (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) :
    (ZeroFreeHalfPlane.toNNRealInProof_2 (minMaxMaxLam t lam) e om i μ : ℝ) = SpaceIsCompactCondition.mvPolynomialBound_3 e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) i ∧
      (ZeroFreeHalfPlane.toNNRealInProof_3 e om i μ : ℝ) = SpaceIsCompactCondition.toNNRealInProof_4 e (iioIffEval om μ) i := by
  exact ⟨Real.coe_toNNReal _ (le_max_right _ _), Real.coe_toNNReal _ (le_max_right _ _)⟩

theorem lamBound_9 (h : LamValuePosKPosLamData t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (lamInProof_6 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (lamInProof_8 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (lamInProof_7 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (lamInProof_10 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (lamInProof_11 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (mvPolynomialInlIdentityMem t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (subringMvPowerSeries_2 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (ZeroFreeHalfPlane.toNNRealInProof_2 (minMaxMaxLam t lam) e om i μ : ℝ) ≤ S + n + 2 ∧ (ZeroFreeHalfPlane.toNNRealInProof_3 e om i μ : ℝ) ≤ S + n + 2 := by
  have hS : ∀ i, iioIffEval om μ i ≤ S := fun i => h.subringIdentityLeLam i μ
  have hw0 : 0 ≤ iioIffEval om μ 0 := (om 0 μ).2
  have hS0 : 0 ≤ S := hw0.trans (hS 0)
  have hB0 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have htargetInProof : ∀ x : ℝ, x ≤ S + 1 + n → x ≤ S + n + 2 := fun x hx => by linarith
  refine ⟨lamLeB (fun e al primrecGtUnpair_2 ω => SpaceIsCompactCondition.p e al primrecGtUnpair_2 ω n) t lam e om i μ _ hB0 fun hμ => htargetInProof _
      ((SpaceIsCompactCondition.addNonneg (orderReductionHypothesesCoeffGt h hμ) i).2.2.1.trans (addBound_186 (orderReductionHypothesesCoeffGt h hμ) hS)),
    lamLeB (fun e al primrecGtUnpair_2 ω => SpaceIsCompactCondition.q e al primrecGtUnpair_2 ω n) t lam e om i μ _ hB0 fun hμ => htargetInProof _
      (((SpaceIsCompactCondition.addNonneg (orderReductionHypothesesCoeffGt h hμ) i).2.1.trans (SpaceIsCompactCondition.addNonneg (orderReductionHypothesesCoeffGt h hμ) i).2.2.1).trans
        (addBound_186 (orderReductionHypothesesCoeffGt h hμ) hS)),
    lamLeB (fun e al primrecGtUnpair_2 ω => SpaceIsCompactCondition.minInProof e al primrecGtUnpair_2 ω n) t lam e om i μ _ hB0 fun hμ => htargetInProof _
      (addBound_169 (orderReductionHypothesesCoeffGt h hμ) hS i),
    lamLeB (fun e al primrecGtUnpair_2 ω => SpaceIsCompactCondition.toNNRealInProof_9 e al primrecGtUnpair_2 ω n) t lam e om i μ _ hB0 fun hμ => htargetInProof _
      (addBound_201 (orderReductionHypothesesCoeffGt h hμ) hS i),
    lamLeB (fun e al primrecGtUnpair_2 ω i => if i < n then SpaceIsCompactCondition.minInProof_2 e al primrecGtUnpair_2 ω n i - 1 / 2 else 0) t lam e om i μ _ hB0
      fun hμ => htargetInProof _ (subLeAdd_6 (orderReductionHypothesesCoeffGt h hμ) hS i),
    lamLeB (fun e al primrecGtUnpair_2 ω i => if i < n then SpaceIsCompactCondition.spanUniv_5 e al primrecGtUnpair_2 ω n i - 1 / 2 else 0) t lam e om i μ _ hB0
      fun hμ => htargetInProof _ (subLeAdd_5 (orderReductionHypothesesCoeffGt h hμ) hS i),
    lamLeB (fun e al primrecGtUnpair_2 ω i => if i ≤ n then SpaceIsCompactCondition.a' e al primrecGtUnpair_2 ω n i else 0) t lam e om i μ _ hB0
      fun hμ => htargetInProof _ (leSupMemUnivLe (orderReductionHypothesesCoeffGt h hμ) hS i),
    lamLeB (fun e al primrecGtUnpair_2 ω i => if i < n then SpaceIsCompactCondition.c' e al primrecGtUnpair_2 ω n i else 0) t lam e om i μ _ hB0
      fun hμ => htargetInProof _ (addBound_15 (orderReductionHypothesesCoeffGt h hμ) hS i), ?_, ?_⟩
  · rw [(toNNRealEqCoeffGt t lam e om i μ).1]
    have h1 : SpaceIsCompactCondition.mvPolynomialBound_3 e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) i ≤ S + 1 :=
      toNNRealLeAdd _ (lamLeOne_2 h μ) h.valuePos hS hw0 i
    linarith
  · rw [(toNNRealEqCoeffGt t lam e om i μ).2]
    have h1 : SpaceIsCompactCondition.toNNRealInProof_4 e (iioIffEval om μ) i ≤ S + 1 := toNNRealLeAdd_2 h.valuePos hS hw0 i
    linarith

end ZeroFreeHalfPlane.ToNNRealZeroKPosTheory
