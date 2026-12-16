module
public import P.LogMeasureWeights.InterlacedWeightRecursion.LamKPos
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.LogMeasureWeights.InterlacedWeightRecursion.SubmoduleZModCondition
public import P.LogMeasureWeights.InterlacedWeightRecursion.AbsAddLeMeasurableCoeNnrealReal
public import P.LogMeasureWeights.InterlacedWeightRecursion.RealToNNRealToNNRealLeToNNReal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.AeOfAllMinLtIffTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules ToNNRealZeroKPosTheory Cone KPosRealToNNRealTheory

def toNNRealInProof_18 (t : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then t.toNNReal * (om i μ + 1) else 0

def expMaxSqrt (t : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => t.toNNReal * om i μ

def towerConstants (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then om i μ + 1 else 0

def matrixInProof_63 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then mvPolynomialInlIdentityMem t lam e om n i μ else 0

def matrixZMod (t : ℝ) : ℝ → ℝ≥0 := fun μ => (min μ t).toNNReal

def toNNRealInProof_15 : ℝ → ℝ≥0 := fun μ => μ.toNNReal

def toNNRealLam (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := ZeroFreeHalfPlane.toNNRealInProof_2 (minMaxMaxLam t lam) e om

def toNNRealInProof_7 (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := ZeroFreeHalfPlane.toNNRealInProof_3 e om

def lamInProof_19 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => pS t lam e om n i μ - lamInProof_6 t lam e om n i μ

def lamToNNReal_2 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => lam.toNNReal * (lamInProof_19 t lam e om n i μ + toNNRealLam t lam e om i μ - toNNRealInProof_7 e om i μ)

def mvPolynomialInProof_139 (p : ℕ) [Fact p.Prime] (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  cardEqT p n (fun i μ => a i μ + c i μ) (lamInProof_6 t lam e om n) +
    ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c i)) (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n i))

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
private lemma toNNRealGt_4 (hw : IooCondition) : MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p toNNRealInProof_15 μ : ℝ)) := measurableConditionGtToNNReal_2 hw

omit [Fact p.Prime] in
private lemma matrixZModGt_2 (t : ℝ) : MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (matrixZMod t) μ : ℝ)) := (MBImpl.matrixZMod t).boundedDegreeRename_2

private lemma matrixZModEqMin (h : LamValuePosKPosLamData t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) : (matrixZMod t μ : ℝ) = min μ t :=
  Real.coe_toNNReal _ (le_min hμ.le h.valuePos_5.le)

private lemma toNNRealIdentity_16 {μ : ℝ} (hμ : 0 < μ) : (toNNRealInProof_15 μ : ℝ) = μ := Real.coe_toNNReal _ hμ.le

private lemma toNNRealEqAdd (h : LamValuePosKPosLamData t lam e S k i₀ n om) {i : ℕ} (hi : i < n) (μ : ℝ) :
    (toNNRealInProof_18 t om n i μ : ℝ) = t * (ToNNRealZeroKPosTheory.iioIffEval om μ i + 1) := by
  simp only [toNNRealInProof_18, hi, ite_true, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ h.valuePos_5.le]
  rfl

private lemma mulIdentity_656 (h : LamValuePosKPosLamData t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (expMaxSqrt t om i μ : ℝ) = t * ToNNRealZeroKPosTheory.iioIffEval om μ i := by
  simp only [expMaxSqrt, NNReal.coe_mul, Real.coe_toNNReal _ h.valuePos_5.le]
  rfl

private lemma towerConstantsEqAdd {i : ℕ} (hi : i < n) (μ : ℝ) :
    (towerConstants om n i μ : ℝ) = ToNNRealZeroKPosTheory.iioIffEval om μ i + 1 := by
  simp only [towerConstants, hi, ite_true, NNReal.coe_add, NNReal.coe_one]
  rfl

private lemma matrixEqCoeffGt (h : LamValuePosKPosLamData t lam e S k i₀ n om) {i : ℕ} (hi : i < n) {μ : ℝ} (hμ : 0 < μ) :
    (matrixInProof_63 t lam e om n i μ : ℝ) =
      SpaceIsCompactCondition.a' e (ToNNRealZeroKPosTheory.coeffGt t μ) (ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ) (ToNNRealZeroKPosTheory.iioIffEval om μ) n i := by
  simp only [matrixInProof_63, hi, ite_true]
  exact (ToNNRealZeroKPosTheory.lamEqCoeffGt h hμ i).2.2.2 hi.le

private lemma lamEqCoeffGt_3 (i : ℕ) (μ : ℝ) :
    (toNNRealLam t lam e om i μ : ℝ) = SpaceIsCompactCondition.mvPolynomialBound_3 e (ToNNRealZeroKPosTheory.coeffGt t μ) (ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ) (ToNNRealZeroKPosTheory.iioIffEval om μ) i :=
  (ToNNRealZeroKPosTheory.toNNRealEqCoeffGt t lam e om i μ).1

private lemma toNNRealIdentity_22 (i : ℕ) (μ : ℝ) : (toNNRealInProof_7 e om i μ : ℝ) = SpaceIsCompactCondition.toNNRealInProof_4 e (ToNNRealZeroKPosTheory.iioIffEval om μ) i :=
  (ToNNRealZeroKPosTheory.toNNRealEqCoeffGt 1 1 e om i μ).2

private lemma toNNRealLeLam (h : LamValuePosKPosLamData t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    toNNRealInProof_7 e om i μ ≤ toNNRealLam t lam e om i μ := by
  rw [← NNReal.coe_le_coe, lamEqCoeffGt_3, toNNRealIdentity_22]
  exact (SpaceIsCompactCondition.addBound_79 (ToNNRealZeroKPosTheory.orderReductionHypothesesCoeffGt h hμ) i).1

private lemma lamEqCoeffGt_4 (h : LamValuePosKPosLamData t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ((toNNRealLam t lam e om i μ - toNNRealInProof_7 e om i μ : ℝ≥0) : ℝ) =
      SpaceIsCompactCondition.mvPolynomialBound_3 e (ToNNRealZeroKPosTheory.coeffGt t μ) (ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ) (ToNNRealZeroKPosTheory.iioIffEval om μ) i - SpaceIsCompactCondition.toNNRealInProof_4 e (ToNNRealZeroKPosTheory.iioIffEval om μ) i := by
  rw [NNReal.coe_sub (toNNRealLeLam h i hμ), lamEqCoeffGt_3, toNNRealIdentity_22]

private lemma lamEqCoeffGt_2 (h : LamValuePosKPosLamData t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (lamInProof_19 t lam e om n i μ : ℝ) = SpaceIsCompactCondition.rankLeMinpoly e (ToNNRealZeroKPosTheory.coeffGt t μ) (ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ) (ToNNRealZeroKPosTheory.iioIffEval om μ) i := by
  obtain ⟨hp, hq, -⟩ := ToNNRealZeroKPosTheory.lamEqCoeffGt h hμ i
  have hle := (SpaceIsCompactCondition.addNonneg (ToNNRealZeroKPosTheory.orderReductionHypothesesCoeffGt h hμ) i).2.1
  unfold lamInProof_19
  rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe, hp, hq]; exact hle), hp, hq]
  unfold SpaceIsCompactCondition.p
  ring

private lemma lamIdentity_41 (h : LamValuePosKPosLamData t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (lamToNNReal_2 t lam e om n i μ : ℝ) = lam * (SpaceIsCompactCondition.rankLeMinpoly e (ToNNRealZeroKPosTheory.coeffGt t μ) (ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ) (ToNNRealZeroKPosTheory.iioIffEval om μ) i +
      SpaceIsCompactCondition.mvPolynomialBound_3 e (ToNNRealZeroKPosTheory.coeffGt t μ) (ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ) (ToNNRealZeroKPosTheory.iioIffEval om μ) i - SpaceIsCompactCondition.toNNRealInProof_4 e (ToNNRealZeroKPosTheory.iioIffEval om μ) i) := by
  unfold lamToNNReal_2
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (lamStrictBound h).le,
    NNReal.coe_sub ((toNNRealLeLam h i hμ).trans le_add_self), NNReal.coe_add, lamEqCoeffGt_2 h i hμ, lamEqCoeffGt_3, toNNRealIdentity_22]

theorem measurableConditionToNNReal_2 (h : LamValuePosKPosLamData t lam e S k i₀ n om) :
    MeasurableCondition n (toNNRealInProof_18 t om n) ∧ MeasurableCondition n (expMaxSqrt t om) ∧ MeasurableCondition n (towerConstants om n) ∧ MeasurableCondition n (matrixInProof_63 t lam e om n) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := h.of_applyInProof
  have hinImpl := addLeN_2 h
  obtain ⟨-, -, -, ⟨isCoprimeAlgebraMap_2, ⟨fMemTop, hBA⟩, hAa, -⟩⟩ := ToNNRealZeroKPosTheory.measurableConditionLam_2 h
  refine ⟨⟨fun m => ?_, ⟨t.toNNReal * (B + 1), fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨t.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨B + 1, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨fMemTop, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩⟩
  · have := hm m; unfold toNNRealInProof_18; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [toNNRealInProof_18]; split_ifs <;> first | exact bot_le | (have := hB m μ; gcongr)
  · simp only [toNNRealInProof_18]; split_ifs <;> first | omega | exact bot_le | (have := ha m μ; gcongr)
  · funext μ; simp only [toNNRealInProof_18, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have := hm m; unfold expMaxSqrt; fun_prop
  · have := hB m μ; dsimp only [expMaxSqrt]; gcongr
  · have := ha m μ; dsimp only [expMaxSqrt]; gcongr
  · funext μ; simp [expMaxSqrt, hz m (hinImpl.trans hnm)]
  · have := hm m; unfold towerConstants; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [towerConstants]; split_ifs <;> first | exact bot_le | (have := hB m μ; gcongr)
  · simp only [towerConstants]; split_ifs <;> first | omega | exact bot_le | (have := ha m μ; gcongr)
  · funext μ; simp only [towerConstants, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have := isCoprimeAlgebraMap_2 m; unfold matrixInProof_63; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [matrixInProof_63]; split_ifs <;> first | exact bot_le | exact hBA m μ
  · simp only [matrixInProof_63]; split_ifs <;> first | omega | exact bot_le | exact hAa m μ
  · funext μ; simp only [matrixInProof_63, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)

theorem finitePlaceLeInfinitePlace (hw : IooCondition) (h : LamValuePosKPosLamData t lam e S k i₀ n om) :
    (k : ℝ) * (cardEqT p n (fun i μ => toNNRealInProof_18 t om n i μ + expMaxSqrt t om i μ) (toNNRealInProof_7 e om) +
        ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (fun μ => expMaxSqrt t om i μ + matrixZMod t μ))
          (ZeroFreeHalfPlane.aevalEqRange p (fun μ => toNNRealLam t lam e om i μ - toNNRealInProof_7 e om i μ))) -
      ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (fun μ => toNNRealLam t lam e om i μ - toNNRealInProof_7 e om i μ)) (ZeroFreeHalfPlane.aevalEqRange p toNNRealInProof_15) -
      lam * SpaceIsCompactCondition.polynomialMvPolynomial e * (eNNRealLeMetric p n (toNNRealLam t lam e om) + eNNRealLeMetric p n (toNNRealInProof_7 e om)) =
    lam * (cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) + cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om)) := by
  obtain ⟨hA, hC, -, -⟩ := measurableConditionToNNReal_2 h
  obtain ⟨hbx, hby⟩ : MeasurableCondition n (toNNRealLam t lam e om) ∧ MeasurableCondition n (toNNRealInProof_7 e om) := ToNNRealZeroKPosTheory.measurableConditionToNNReal h
  have boundedDegreeMvPolynomial_42 := fun i => (MBImpl.of_applyInProof hbx i).boundedDegreeRename_2 (p := p)
  have hOfApplyIdentity_3 := fun i => (MBImpl.of_applyInProof hby i).boundedDegreeRename_2 (p := p)
  have hOfApplyIdentity_4 := fun i => ((MBImpl.of_applyInProof hA i).add (MBImpl.of_applyInProof hC i)).boundedDegreeRename_2 (p := p)
  have hMatrixZModIdentity_3 : ∀ i, MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (fun μ => expMaxSqrt t om i μ + matrixZMod t μ) μ : ℝ)) :=
    fun i => ((MBImpl.of_applyInProof hC i).add (MBImpl.matrixZMod t)).boundedDegreeRename_2
  have addBound_13 := fun i => ((MBImpl.of_applyInProof hbx i).intermediateFieldGt (MBImpl.of_applyInProof hby i)).boundedDegreeRename_2 (p := p)
  unfold cardEqT
  rw [rangeIdentity_57 hOfApplyIdentity_4 hOfApplyIdentity_3, rangeIdentity_57 hMatrixZModIdentity_3 addBound_13, rangeIdentity_57 addBound_13 (fun _ => toNNRealGt_4 hw), matrixEqRange boundedDegreeMvPolynomial_42, matrixEqRange hOfApplyIdentity_3,
    rangeIdentity_57 boundedDegreeMvPolynomial_42 boundedDegreeMvPolynomial_42, rangeIdentity_57 hOfApplyIdentity_3 hOfApplyIdentity_3, addNonneg_2 (measurableConditionGtRange hOfApplyIdentity_4 hOfApplyIdentity_3) (measurableConditionGtRange hMatrixZModIdentity_3 addBound_13), integrableGtMeasure p (k : ℝ),
    addNonneg_2 (measurableConditionGtRange_2 boundedDegreeMvPolynomial_42) (measurableConditionGtRange_2 hOfApplyIdentity_3), integrableGtMeasure p (lam * SpaceIsCompactCondition.polynomialMvPolynomial e),
    isIntegralInProof_7 (((measurableConditionGtRange hOfApplyIdentity_4 hOfApplyIdentity_3).add (measurableConditionGtRange hMatrixZModIdentity_3 addBound_13)).algebraMapInProof_6 _) (measurableConditionGtRange addBound_13 (fun _ => toNNRealGt_4 hw)),
    isIntegralInProof_7 ((((measurableConditionGtRange hOfApplyIdentity_4 hOfApplyIdentity_3).add (measurableConditionGtRange hMatrixZModIdentity_3 addBound_13)).algebraMapInProof_6 _).intermediateFieldGt (measurableConditionGtRange addBound_13 (fun _ => toNNRealGt_4 hw)))
      (((measurableConditionGtRange_2 boundedDegreeMvPolynomial_42).add (measurableConditionGtRange_2 hOfApplyIdentity_3)).algebraMapInProof_6 _),
    addNonneg_2 (measurableConditionGtRange boundedDegreeMvPolynomial_42 boundedDegreeMvPolynomial_42) (measurableConditionGtRange hOfApplyIdentity_3 hOfApplyIdentity_3), integrableGtMeasure p lam]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
  · have h0 := lPos_2 hw hμ
    have hs := SpaceIsCompactCondition.rangeIdentity_90 (ToNNRealZeroKPosTheory.orderReductionHypothesesCoeffGt h h0)
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hs
    simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← mul_zero lam, ← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [NNReal.coe_add]
    rw [lamEqCoeffGt_4 h i h0, toNNRealEqAdd h hi', mulIdentity_656 h, matrixZModEqMin h h0, toNNRealIdentity_16 h0, lamEqCoeffGt_3, toNNRealIdentity_22]
    have hminImpl := coeffGtEqMin h h0
    have hph := lamIdentity_23 h h0
    have hl := h.univIdentity
    generalize SpaceIsCompactCondition.mvPolynomialBound_3 e (ToNNRealZeroKPosTheory.coeffGt t μ) (ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ) (ToNNRealZeroKPosTheory.iioIffEval om μ) i = X
    generalize SpaceIsCompactCondition.toNNRealInProof_4 e (ToNNRealZeroKPosTheory.iioIffEval om μ) i = Y
    generalize ToNNRealZeroKPosTheory.coeffGt t μ = A at hminImpl ⊢
    generalize ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ = F at hph ⊢
    generalize ToNNRealZeroKPosTheory.iioIffEval om μ i = W
    generalize min μ t = m at hminImpl ⊢
    linear_combination (-((2 * W + 1) * Y + W * (X - Y) + A * (X - Y))) * hl - ((k : ℝ) * (X - Y)) * hminImpl +
      (X - Y) * hph
  · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]

theorem mvPolynomialEqLam (hw : IooCondition) (h : LamValuePosKPosLamData t lam e S k i₀ n om) :
    mvPolynomialInProof_139 p t lam e om n (matrixInProof_63 t lam e om n) (subringMvPowerSeries_2 t lam e om n) - mvPolynomialInProof_139 p t lam e om n (towerConstants om n) om =
      cardEqT p n (pS t lam e om n) (pS t lam e om n) + cardEqT p n (lamInProof_6 t lam e om n) (lamInProof_6 t lam e om n) ∧
    cardEqT p n (pS t lam e om n) (pS t lam e om n) = finrankZMod p n (subringMvPowerSeries_2 t lam e om n) om ∧
    cardEqT p n (lamInProof_6 t lam e om n) (lamInProof_6 t lam e om n) = finrankZMod p n (matrixInProof_63 t lam e om n) (towerConstants om n) := by
  obtain ⟨hp, hq, -, -⟩ := ToNNRealZeroKPosTheory.measurableConditionLam h
  obtain ⟨-, -, hc, -⟩ := ToNNRealZeroKPosTheory.measurableConditionLam_2 h
  obtain ⟨-, -, hO, hA⟩ := measurableConditionToNNReal_2 h
  have hT : ∀ i, MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n i) μ : ℝ)) := fun i =>
    (MBImpl.intermediateFieldGt (MBImpl.of_applyInProof hp i) (MBImpl.of_applyInProof hq i)).boundedDegreeRename_2
  have matrixInProof_86 := fun i => (MBImpl.of_applyInProof hp i).boundedDegreeRename_2 (p := p)
  have bQ := fun i => (MBImpl.of_applyInProof hq i).boundedDegreeRename_2 (p := p)
  have boundedDegreeMvPolynomial_6 := fun i => (MBImpl.of_applyInProof hc i).boundedDegreeRename_2 (p := p)
  have rootsInProof_2 := fun i => (MBImpl.of_applyInProof h.of_applyInProof i).boundedDegreeRename_2 (p := p)
  have bAImpl := fun i => (MBImpl.of_applyInProof hA i).boundedDegreeRename_2 (p := p)
  have subInProof_39 := fun i => (MBImpl.of_applyInProof hO i).boundedDegreeRename_2 (p := p)
  have hOfApplyIdentity_4 := fun i => ((MBImpl.of_applyInProof hA i).add (MBImpl.of_applyInProof hc i)).boundedDegreeRename_2 (p := p)
  have hOfApplyIdentity_10 := fun i => ((MBImpl.of_applyInProof hO i).add (MBImpl.of_applyInProof h.of_applyInProof i)).boundedDegreeRename_2 (p := p)
  refine ⟨?_, ?_, ?_⟩
  · unfold mvPolynomialInProof_139 cardEqT
    rw [rangeIdentity_57 hOfApplyIdentity_4 bQ, rangeIdentity_57 boundedDegreeMvPolynomial_6 hT, rangeIdentity_57 hOfApplyIdentity_10 bQ, rangeIdentity_57 rootsInProof_2 hT, rangeIdentity_57 matrixInProof_86 matrixInProof_86, rangeIdentity_57 bQ bQ,
      addNonneg_2 (measurableConditionGtRange hOfApplyIdentity_4 bQ) (measurableConditionGtRange boundedDegreeMvPolynomial_6 hT), addNonneg_2 (measurableConditionGtRange hOfApplyIdentity_10 bQ) (measurableConditionGtRange rootsInProof_2 hT), addNonneg_2 (measurableConditionGtRange matrixInProof_86 matrixInProof_86) (measurableConditionGtRange bQ bQ),
      isIntegralInProof_7 ((measurableConditionGtRange hOfApplyIdentity_4 bQ).add (measurableConditionGtRange boundedDegreeMvPolynomial_6 hT)) ((measurableConditionGtRange hOfApplyIdentity_10 bQ).add (measurableConditionGtRange rootsInProof_2 hT))]
    refine integral_congr_ae (ae_of_all _ fun μ => ?_)
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
    · have h0 := lPos_2 hw hμ
      obtain ⟨hp', hq', hx, -⟩ := ToNNRealZeroKPosTheory.lamEqCoeffGt h h0 i
      obtain ⟨-, -, -, -, hc'⟩ := hx hi'
      simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, NNReal.coe_add]
      rw [matrixEqCoeffGt h hi' h0, hc', hq', hp', lamEqCoeffGt_2 h i h0, towerConstantsEqAdd hi']
      unfold SpaceIsCompactCondition.a' SpaceIsCompactCondition.c' SpaceIsCompactCondition.p; rw [show ToNNRealZeroKPosTheory.iioIffEval om μ i = (om i μ : ℝ) from rfl]; ring
    · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]
  · unfold cardEqT
    rw [rangeIdentity_57 matrixInProof_86 matrixInProof_86, finrankZModEqRange boundedDegreeMvPolynomial_6 rootsInProof_2]
    refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
    · have h0 := lPos_2 hw hμ
      obtain ⟨hp', -, hx, -⟩ := ToNNRealZeroKPosTheory.lamEqCoeffGt h h0 i
      obtain ⟨-, -, -, -, hc'⟩ := hx hi'
      simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
      rw [hc', hp']
      unfold SpaceIsCompactCondition.c'; rw [show ToNNRealZeroKPosTheory.iioIffEval om μ i = (om i μ : ℝ) from rfl]; ring
    · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]
  · unfold cardEqT
    rw [rangeIdentity_57 bQ bQ, finrankZModEqRange bAImpl subInProof_39]
    refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
    · have h0 := lPos_2 hw hμ
      obtain ⟨-, hq', -, -⟩ := ToNNRealZeroKPosTheory.lamEqCoeffGt h h0 i
      simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
      rw [matrixEqCoeffGt h hi' h0, hq', towerConstantsEqAdd hi']
      unfold SpaceIsCompactCondition.a'; ring
    · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]

theorem rangeIdentity_52 (hw : IooCondition) (h : LamValuePosKPosLamData t lam e S k i₀ n om) :
    ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (matrixZMod t)) (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n i)) =
      ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n i)) (ZeroFreeHalfPlane.aevalEqRange p toNNRealInProof_15) := by
  obtain ⟨hp, hq, -, -⟩ := ToNNRealZeroKPosTheory.measurableConditionLam h
  have hT : ∀ i, MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n i) μ : ℝ)) := fun i =>
    (MBImpl.intermediateFieldGt (MBImpl.of_applyInProof hp i) (MBImpl.of_applyInProof hq i)).boundedDegreeRename_2
  rw [rangeIdentity_57 (fun _ => matrixZModGt_2 t) hT, rangeIdentity_57 hT (fun _ => toNNRealGt_4 hw)]
  refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i _ => ?_)
  by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
  · have h0 := lPos_2 hw hμ
    simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
    rw [matrixZModEqMin h h0, toNNRealIdentity_16 h0, mul_comm]
    rcases (NNReal.coe_nonneg (lamInProof_19 t lam e om n i μ)).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul, zero_mul]
    · have h2 := SpaceIsCompactCondition.cardLePow_2 (ToNNRealZeroKPosTheory.orderReductionHypothesesCoeffGt h h0) i
      rw [lamEqCoeffGt_2 h i h0] at h1
      have h3 := coeffGtEqMin h h0
      have ht := h.valuePos_5
      have h4 : min μ t < t := by rw [← h3]; nlinarith
      rw [min_eq_left ((min_lt_iff.1 h4).resolve_right (lt_irrefl t)).le]
  · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]

theorem lamIdentity_20 (hw : IooCondition) (h : LamValuePosKPosLamData t lam e S k i₀ n om) :
    (k : ℝ) * t * (cardEqT p n (fun i μ => lamInProof_8 t lam e om n i μ + lamInProof_7 t lam e om n i μ) (lamInProof_6 t lam e om n) +
        ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_8 t lam e om n i)) (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n i))) -
      ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n i)) (ZeroFreeHalfPlane.aevalEqRange p toNNRealInProof_15) =
    lam * (cardEqT p n (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ) (pS t lam e om n) +
      cardEqT p n (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ) (lamInProof_6 t lam e om n)) := by
  obtain ⟨hp, hq, hx, hy⟩ := ToNNRealZeroKPosTheory.measurableConditionLam h
  obtain ⟨hbx, hby⟩ : MeasurableCondition n (toNNRealLam t lam e om) ∧ MeasurableCondition n (toNNRealInProof_7 e om) := ToNNRealZeroKPosTheory.measurableConditionToNNReal h
  have hT : ∀ i, MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n i) μ : ℝ)) := fun i =>
    (MBImpl.intermediateFieldGt (MBImpl.of_applyInProof hp i) (MBImpl.of_applyInProof hq i)).boundedDegreeRename_2
  have matrixInProof_86 := fun i => (MBImpl.of_applyInProof hp i).boundedDegreeRename_2 (p := p)
  have bQ := fun i => (MBImpl.of_applyInProof hq i).boundedDegreeRename_2 (p := p)
  have mvPolynomialBound_3 := fun i => (MBImpl.of_applyInProof hx i).boundedDegreeRename_2 (p := p)
  have hOfApplyIdentity_2 := fun i => ((MBImpl.of_applyInProof hx i).add (MBImpl.of_applyInProof hy i)).boundedDegreeRename_2 (p := p)
  have hOfApplyIdentity_5 := fun i => ((MBImpl.of_applyInProof hp i).add (MBImpl.of_applyInProof hbx i)).boundedDegreeRename_2 (p := p)
  have hOfApplyIdentity_8 := fun i => ((MBImpl.of_applyInProof hq i).add (MBImpl.of_applyInProof hby i)).boundedDegreeRename_2 (p := p)
  unfold cardEqT
  rw [rangeIdentity_57 hOfApplyIdentity_2 bQ, rangeIdentity_57 mvPolynomialBound_3 hT, rangeIdentity_57 hT (fun _ => toNNRealGt_4 hw), rangeIdentity_57 hOfApplyIdentity_5 matrixInProof_86, rangeIdentity_57 hOfApplyIdentity_8 bQ,
    addNonneg_2 (measurableConditionGtRange hOfApplyIdentity_2 bQ) (measurableConditionGtRange mvPolynomialBound_3 hT), addNonneg_2 (measurableConditionGtRange hOfApplyIdentity_5 matrixInProof_86) (measurableConditionGtRange hOfApplyIdentity_8 bQ), integrableGtMeasure p ((k : ℝ) * t), integrableGtMeasure p lam,
    isIntegralInProof_7 (((measurableConditionGtRange hOfApplyIdentity_2 bQ).add (measurableConditionGtRange mvPolynomialBound_3 hT)).algebraMapInProof_6 _) (measurableConditionGtRange hT (fun _ => toNNRealGt_4 hw))]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
  · have h0 := lPos_2 hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := ToNNRealZeroKPosTheory.lamEqCoeffGt h h0 i
    obtain ⟨hAddLeX, hExpEqTransLe, -, -, -⟩ := hxy hi'
    simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, NNReal.coe_add]
    have hτ := NNReal.coe_nonneg (lamInProof_19 t lam e om n i μ)
    rw [hAddLeX, hExpEqTransLe, hq', hp', lamEqCoeffGt_2 h i h0, toNNRealIdentity_16 h0, lamEqCoeffGt_3, toNNRealIdentity_22]
    rw [lamEqCoeffGt_2 h i h0] at hτ
    have hk : SpaceIsCompactCondition.rankLeMinpoly e (ToNNRealZeroKPosTheory.coeffGt t μ) (ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ) (ToNNRealZeroKPosTheory.iioIffEval om μ) i *
        SpaceIsCompactCondition.zilberPinkHeightsIdentity e (ToNNRealZeroKPosTheory.coeffGt t μ) (ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ) (ToNNRealZeroKPosTheory.iioIffEval om μ) i =
        SpaceIsCompactCondition.rankLeMinpoly e (ToNNRealZeroKPosTheory.coeffGt t μ) (ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ) (ToNNRealZeroKPosTheory.iioIffEval om μ) i * ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ := by
      rcases hτ.eq_or_lt with h1 | h1
      · rw [← h1, zero_mul, zero_mul]
      · rw [(SpaceIsCompactCondition.minEqLeftLe (ToNNRealZeroKPosTheory.orderReductionHypothesesCoeffGt h h0) i hi' h1).1]
    have hph := lamIdentity_23 h h0
    have hl := h.univIdentity
    unfold SpaceIsCompactCondition.minInProof SpaceIsCompactCondition.toNNRealInProof_9 SpaceIsCompactCondition.p
    generalize SpaceIsCompactCondition.rankLeMinpoly e (ToNNRealZeroKPosTheory.coeffGt t μ) (ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ) (ToNNRealZeroKPosTheory.iioIffEval om μ) i = T at hk ⊢
    generalize SpaceIsCompactCondition.zilberPinkHeightsIdentity e (ToNNRealZeroKPosTheory.coeffGt t μ) (ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ) (ToNNRealZeroKPosTheory.iioIffEval om μ) i = K at hk ⊢
    generalize ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ = F at hk hph ⊢
    generalize SpaceIsCompactCondition.q e (ToNNRealZeroKPosTheory.coeffGt t μ) F (ToNNRealZeroKPosTheory.iioIffEval om μ) n i = Q
    generalize SpaceIsCompactCondition.mvPolynomialBound_3 e (ToNNRealZeroKPosTheory.coeffGt t μ) F (ToNNRealZeroKPosTheory.iioIffEval om μ) i = X
    generalize SpaceIsCompactCondition.toNNRealInProof_4 e (ToNNRealZeroKPosTheory.iioIffEval om μ) i = Y
    linear_combination ((k : ℝ) * t) * hk - (T * F + ((Q + T + X) * (Q + T) + (Q + Y) * Q)) * hl + T * hph
  · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]

theorem lamIdentity_9 (hw : IooCondition) (h : LamValuePosKPosLamData t lam e S k i₀ n om) :
    cardEqT p n (fun i μ => lam.toNNReal * (lamInProof_8 t lam e om n i μ + lamInProof_7 t lam e om n i μ))
        (fun i μ => lam.toNNReal * (lamInProof_8 t lam e om n i μ + lamInProof_7 t lam e om n i μ)) / 2 +
      cardEqT p n (lamToNNReal_2 t lam e om n) (lamToNNReal_2 t lam e om n) / 2 =
    lam ^ 2 * (cardEqT p n (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ)
        (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ) +
      cardEqT p n (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ) (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ)) := by
  obtain ⟨hp, hq, hx, hy⟩ := ToNNRealZeroKPosTheory.measurableConditionLam h
  obtain ⟨hbx, hby⟩ : MeasurableCondition n (toNNRealLam t lam e om) ∧ MeasurableCondition n (toNNRealInProof_7 e om) := ToNNRealZeroKPosTheory.measurableConditionToNNReal h
  have bG : ∀ i, MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (lamToNNReal_2 t lam e om n i) μ : ℝ)) := fun i =>
    (((MBImpl.intermediateFieldGt (MBImpl.of_applyInProof hp i) (MBImpl.of_applyInProof hq i)).add (MBImpl.of_applyInProof hbx i)).intermediateFieldGt (MBImpl.of_applyInProof hby i)).algebraMapInProof_6 _ |>.boundedDegreeRename_2
  have bL : ∀ i, MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p
      (fun μ => lam.toNNReal * (lamInProof_8 t lam e om n i μ + lamInProof_7 t lam e om n i μ)) μ : ℝ)) :=
    fun i => (((MBImpl.of_applyInProof hx i).add (MBImpl.of_applyInProof hy i)).algebraMapInProof_6 _).boundedDegreeRename_2
  have hOfApplyIdentity_5 := fun i => ((MBImpl.of_applyInProof hp i).add (MBImpl.of_applyInProof hbx i)).boundedDegreeRename_2 (p := p)
  have hOfApplyIdentity_8 := fun i => ((MBImpl.of_applyInProof hq i).add (MBImpl.of_applyInProof hby i)).boundedDegreeRename_2 (p := p)
  unfold cardEqT
  rw [rangeIdentity_57 bL bL, rangeIdentity_57 bG bG, rangeIdentity_57 hOfApplyIdentity_5 hOfApplyIdentity_5, rangeIdentity_57 hOfApplyIdentity_8 hOfApplyIdentity_8, div_eq_inv_mul, div_eq_inv_mul,
    integrableGtMeasure p (2 : ℝ)⁻¹, integrableGtMeasure p (2 : ℝ)⁻¹,
    addNonneg_2 ((measurableConditionGtRange bL bL).algebraMapInProof_6 _) ((measurableConditionGtRange bG bG).algebraMapInProof_6 _), addNonneg_2 (measurableConditionGtRange hOfApplyIdentity_5 hOfApplyIdentity_5) (measurableConditionGtRange hOfApplyIdentity_8 hOfApplyIdentity_8),
    integrableGtMeasure p (lam ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
  · have h0 := lPos_2 hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := ToNNRealZeroKPosTheory.lamEqCoeffGt h h0 i
    obtain ⟨hAddLeX, hExpEqTransLe, -, -, -⟩ := hxy hi'
    simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, NNReal.coe_add, NNReal.coe_mul]
    rw [lamIdentity_41 h i h0, hAddLeX, hExpEqTransLe, hq', hp', lamEqCoeffGt_3, toNNRealIdentity_22, Real.coe_toNNReal _ (lamStrictBound h).le]
    unfold SpaceIsCompactCondition.minInProof SpaceIsCompactCondition.toNNRealInProof_9 SpaceIsCompactCondition.p; ring
  · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]

end ZeroFreeHalfPlane.AeOfAllMinLtIffTheory
