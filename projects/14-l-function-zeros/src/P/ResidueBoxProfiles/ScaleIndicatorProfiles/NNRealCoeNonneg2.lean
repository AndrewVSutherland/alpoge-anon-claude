module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.ValRevAeRestrictMemTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem measurableInProof_41 (a : ℝ) (e : ℕ) : Measurable (continuousLinearMapProj_3 a e) := by
  unfold continuousLinearMapProj_3
  exact Continuous.measurable (by fun_prop)

theorem valueNonneg_316 (a : ℝ) (e : ℕ) (μ : ℝ) : 0 ≤ continuousLinearMapProj_3 a e μ := le_max_left _ _

theorem aBound_21 {a μ : ℝ} (ha : 0 ≤ a) (e : ℕ) (hμ : μ < 0.76 * a) : continuousLinearMapProj_3 a e μ ≤ a := by
  unfold continuousLinearMapProj_3
  have := abs_nonneg (a - e * μ)
  exact max_le ha (by linarith)

theorem artinLSeriesBound_5 (i : Fin (r + 1)) : ArtinLSeries.ProjectiveLineCones.matrixZMod r i ≤ r / 2 := by
  unfold ArtinLSeries.ProjectiveLineCones.matrixZMod
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  linarith

theorem measurableSetDep (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (depInProof_20 a B e) := by
  unfold depInProof_20 artinLSeries_5
  refine (hB.diff ?_).inter ?_
  · exact measurableSet_Ici
  · exact measurableSet_lt (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))

theorem measurableSetInProof_6 (a lo : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (rangeFilterDep a lo B) := by
  unfold rangeFilterDep
  refine (MeasurableSet.union ?_ (Finset.measurableSet_biUnion _ fun e _ => measurableSetDep a hB e)).compl
  unfold artinLSeries_5
  exact measurableSet_Ici

theorem artinLSeries_23 (L : PolynomialAPosMeasurableCondition p n) : MeasurableConditionCondition n (indicatorMatrixZMod r L.a L.b L.c) :=
  ArtinLSeries.IndicatorProfiles.CoeZeroMeasurableSetTheory.nNRealCoeNonneg_2 L

theorem depIndicatorPolynomial (L : PolynomialAPosMeasurableCondition p n) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableConditionCondition n (depIndicator r L.a L.c L.polynomialInProof_4 B e) := by
  obtain ⟨hcmImpl, ⟨Bc, hBc⟩, hca, _⟩ := L.measurableConditionPolynomial
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hlowImpl := measurableSetDep (L.a : ℝ) hB e
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (Bc + r / 2) + L.a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine Measurable.indicator ?_ hlowImpl
    by_cases hm : m < L.polynomialInProof_4
    · simp only [hm, ↓reduceIte]
      have hc := hcmImpl m
      have hg := measurableInProof_41 (L.a : ℝ) e
      fun_prop
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · simp only [depIndicator, Set.indicator]
    split_ifs with hμ hm
    · apply Real.toNNReal_le_toNNReal
      have hABound_4 : μ < 0.76 * (L.a : ℝ) := by
        have h := hμ.1.2
        simp only [artinLSeries_5, Set.mem_setOf_eq, not_le] at h
        exact h
      have hc : (L.c m μ : ℝ) ≤ Bc := by exact_mod_cast hBc m μ
      have hg0 := valueNonneg_316 (L.a : ℝ) e μ
      have hg := aBound_21 ha e hABound_4
      have h1 : continuousLinearMapProj_3 L.a e μ * ArtinLSeries.ProjectiveLineCones.matrixZMod r i ≤ continuousLinearMapProj_3 L.a e μ * (r / 2) :=
        mul_le_mul_of_nonneg_left (artinLSeriesBound_5 i) hg0
      have h2 : continuousLinearMapProj_3 L.a e μ * (r / 2) ≤ L.a * (r / 2) := mul_le_mul_of_nonneg_right hg (by positivity)
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * Bc := mul_le_mul_of_nonneg_left hc ha
      have h4 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      linarith
    · exact zero_le'
    · exact zero_le'
  · simp only [depIndicator, Set.indicator]
    split_ifs with hμ h1 h2
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c (m + 1) μ : ℝ) ≤ L.c m μ := by exact_mod_cast hca m μ
      have h3 : (L.a : ℝ) * L.c (m + 1) μ ≤ L.a * L.c m μ := mul_le_mul_of_nonneg_left hc ha
      linarith
    all_goals first
      | exact zero_le'
      | exact le_refl _
      | exact absurd (by omega : m < L.polynomialInProof_4) h2
  · funext μ
    have hD : ¬ m < L.polynomialInProof_4 := by
      have := L.hPolynomialLeN
      omega
    simp [depIndicator, hD]

theorem nNRealCoeNonneg (L : PolynomialAPosMeasurableCondition p n) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableConditionCondition n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) := by
  obtain ⟨hbmImpl, _, hba, hbz⟩ := L.measurableConditionPolynomial_2
  obtain ⟨hcmImpl, ⟨Bc, hBc⟩, hca, hcz⟩ := L.measurableConditionPolynomial
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hrestImpl := measurableSetInProof_6 (L.a : ℝ) L.lo hB
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (Bc + r)).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine Measurable.indicator ?_ hrestImpl
    have hb := hbmImpl m
    have hc := hcmImpl m
    fun_prop
  · simp only [indicatorToNNReal_2, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c m μ : ℝ) ≤ Bc := by exact_mod_cast hBc m μ
      have hb1 : (L.b m μ : ℝ) ≤ 1 := by exact_mod_cast L.hOneBound_5 m μ
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * Bc := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b m μ ≤ L.a * r * 1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      nlinarith
    · exact zero_le'
  · simp only [indicatorToNNReal_2, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c (m + 1) μ : ℝ) ≤ L.c m μ := by exact_mod_cast hca m μ
      have hb : (L.b (m + 1) μ : ℝ) ≤ L.b m μ := by exact_mod_cast hba m μ
      have h3 : (L.a : ℝ) * L.c (m + 1) μ ≤ L.a * L.c m μ := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b (m + 1) μ ≤ L.a * r * L.b m μ :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg ha hr)
      nlinarith
    · exact le_refl _
  · funext μ
    have hb0Impl : L.b m = 0 := hbz m (L.hPolynomialLeN.trans hm)
    have hc0 : L.c m = 0 := hcz m (L.hPolynomialLeN.trans hm)
    simp [indicatorToNNReal_2, hb0Impl, hc0]

end ArtinLSeries.IndicatorProfiles.ValRevAeRestrictMemTheory
