module

public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.ResidueConePoints.ProfileSpans.ConeRevIdentity

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def indicatorMin (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : ℝ≥0 := U.indicator (fun μ => (min (a : ℝ) (e' * μ)).toNNReal) μ

def sqrtInProof_4 (r : ℕ) (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (b : ℕ → ℝ → ℝ≥0) : FinSignTypeAttributeData r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * indicatorMin a U e' μ * b j μ

def indicatorMin_3 (r : ℕ) (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (b c : ℕ → ℝ → ℝ≥0) : FinSignTypeAttributeData r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a - indicatorMin a U e' μ) * b j μ + a * c j μ

end ArtinLSeries.IndicatorProfiles

namespace ArtinLSeries.IndicatorProfiles.APosCoeCastSuccTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem indicatorMinLeA (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : indicatorMin a U e' μ ≤ a := by
  classical
  unfold indicatorMin
  by_cases hμ : μ ∈ U
  · simp only [Set.indicator_apply, if_pos hμ]
    exact Real.toNNReal_le_iff_le_coe.2 (min_le_left _ _)
  · simp [Set.indicator_apply, hμ]

theorem indicatorMinLeToNNReal (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : indicatorMin a U e' μ ≤ ((e' : ℝ) * μ).toNNReal := by
  classical
  unfold indicatorMin
  by_cases hμ : μ ∈ U
  · simp only [Set.indicator_apply, if_pos hμ]
    exact Real.toNNReal_le_toNNReal (min_le_right _ _)
  · simp [Set.indicator_apply, hμ]

theorem measurableIndicatorMin (a : ℝ≥0) {U : Set ℝ} (hU : MeasurableSet U) (e' : ℕ) : Measurable (indicatorMin a U e') := by
  unfold indicatorMin
  exact (Measurable.real_toNNReal (measurable_const.min (measurable_const.mul measurable_id))).indicator hU

theorem sqrtInProof_21 (L : PolynomialAPosMeasurableCondition p n) {U : Set ℝ} (hU : MeasurableSet U) (r e' : ℕ) :
    MeasurableConditionCondition n (sqrtInProof_4 r L.a U e' L.b) := by
  intro i
  refine ⟨fun j => ?_, ⟨(r : ℝ≥0) * L.a, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_const.mul (measurableIndicatorMin L.a hU e')).mul (L.measurableConditionPolynomial_2.1 j)
  · simp only [sqrtInProof_4]
    calc ((r - (i : ℕ) : ℕ) : ℝ≥0) * indicatorMin L.a U e' μ * L.b j μ ≤ (r : ℝ≥0) * L.a * 1 :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le r i)) (indicatorMinLeA _ _ _ _)) (L.hOneBound_5 j μ)
      _ = (r : ℝ≥0) * L.a := mul_one _
  · simp only [sqrtInProof_4]
    exact mul_le_mul' le_rfl (L.measurableConditionPolynomial_2.2.2.1 j μ)
  · funext μ
    simp [sqrtInProof_4, L.measurableConditionPolynomial_2.2.2.2 j (L.hPolynomialLeN.trans hj)]

theorem indicatorMin_4 (L : PolynomialAPosMeasurableCondition p n) {U : Set ℝ} (hU : MeasurableSet U) (r e' : ℕ) :
    MeasurableConditionCondition n (indicatorMin_3 r L.a U e' L.b L.c) := by
  intro i
  obtain ⟨Bc, hBc⟩ := L.measurableConditionPolynomial.2.1
  refine ⟨fun j => ?_, ⟨(r : ℝ≥0) * L.a + L.a * Bc, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact ((measurable_const.mul (measurable_const.sub (measurableIndicatorMin L.a hU e'))).mul
      (L.measurableConditionPolynomial_2.1 j)).add (measurable_const.mul (L.measurableConditionPolynomial.1 j))
  · simp only [indicatorMin_3]
    refine add_le_add ?_ (mul_le_mul' le_rfl (hBc j μ))
    calc ((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a - indicatorMin L.a U e' μ) * L.b j μ ≤ (r : ℝ≥0) * L.a * 1 :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le r i)) tsub_le_self) (L.hOneBound_5 j μ)
      _ = (r : ℝ≥0) * L.a := mul_one _
  · simp only [indicatorMin_3]
    exact add_le_add (mul_le_mul' le_rfl (L.measurableConditionPolynomial_2.2.2.1 j μ)) (mul_le_mul' le_rfl (L.measurableConditionPolynomial.2.2.1 j μ))
  · funext μ
    simp [indicatorMin_3, L.measurableConditionPolynomial_2.2.2.2 j (L.hPolynomialLeN.trans hj), L.measurableConditionPolynomial.2.2.2 j (L.hPolynomialLeN.trans hj)]

theorem pderivEqMatrixZMod (r : ℕ) (i : Fin r) : ArtinLSeries.ProjectiveLineCones.matrixZMod r i.succ = ArtinLSeries.ProjectiveLineCones.matrixZMod r i.castSucc - 1 := by
  simp only [ArtinLSeries.ProjectiveLineCones.matrixZMod, Fin.val_succ, Fin.coe_castSucc]
  push_cast
  ring

end ArtinLSeries.IndicatorProfiles.APosCoeCastSuccTheory

namespace ArtinLSeries.IndicatorProfiles

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem sqrtIdentity_6 (L : PolynomialAPosMeasurableCondition p n) {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B) {r : ℕ} (hrp : r < p) {e : ℕ} (he : Odd e)
    (e' : ℕ) :
    MeasurableConditionCondition n (sqrtInProof_4 r L.a (depInProof_20 L.a B e) e' L.b) ∧ MeasurableConditionCondition n (indicatorMin_3 r L.a (depInProof_20 L.a B e) e' L.b L.c) ∧
      UnivFilterCondition_2 p (sqrtInProof_4 r L.a (depInProof_20 L.a B e) e' L.b) ∧ UnivFilterCondition_2 p (indicatorMin_3 r L.a (depInProof_20 L.a B e) e' L.b L.c) ∧
      (sqrtInProof_4 r L.a (depInProof_20 L.a B e) e' L.b + indicatorMin_3 r L.a (depInProof_20 L.a B e) e' L.b L.c = L.a • artinLSeries_2 r L.b L.c) ∧
      (e' = 0 → sqrtInProof_4 r L.a (depInProof_20 L.a B e) e' L.b = 0) ∧
      (∀ (i : Fin r) (j : ℕ), ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p,
        sqrtInProof_4 r L.a (depInProof_20 L.a B e) e' L.b i.castSucc j μ ≤
          sqrtInProof_4 r L.a (depInProof_20 L.a B e) e' L.b i.succ j μ + ((e' : ℝ) * μ).toNNReal) ∧
      CastSuccSuccCondition p (depIndicator r L.a L.c L.polynomialInProof_4 B e) := by
  classical
  have hU : MeasurableSet (depInProof_20 L.a B e) := FoldrConsFoldrTheory_2.measurableSetDep _ hB.1 e
  refine ⟨APosCoeCastSuccTheory.sqrtInProof_21 L hU r e', APosCoeCastSuccTheory.indicatorMin_4 L hU r e', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j μ _
    simp only [sqrtInProof_4]
    refine mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ r)) le_rfl) le_rfl
    simp [Fin.val_succ]
  · intro i j μ _
    simp only [indicatorMin_3]
    refine add_le_add (mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ r)) le_rfl) le_rfl) le_rfl
    simp [Fin.val_succ]
  · funext i j μ
    have h := add_tsub_cancel_of_le (APosCoeCastSuccTheory.indicatorMinLeA L.a (depInProof_20 L.a B e) e' μ)
    simp only [sqrtInProof_4, indicatorMin_3, artinLSeries_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc _ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (indicatorMin L.a (depInProof_20 L.a B e) e' μ + (L.a - indicatorMin L.a (depInProof_20 L.a B e) e' μ)) *
          L.b j μ + L.a * L.c j μ := by ring
      _ = _ := by rw [h]; ring
  · rintro rfl
    funext i j μ
    simp [sqrtInProof_4, indicatorMin, Set.indicator_apply, min_eq_right L.a.coe_nonneg]
  · intro i j μ _
    simp only [sqrtInProof_4]
    have hi : r - (i.castSucc : ℕ) = r - (i.succ : ℕ) + 1 := by
      have := i.isLt
      simp only [Fin.val_succ, Fin.coe_castSucc]
      omega
    rw [hi, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, add_le_add_iff_left]
    calc indicatorMin L.a (depInProof_20 L.a B e) e' μ * L.b j μ ≤ indicatorMin L.a (depInProof_20 L.a B e) e' μ * 1 :=
          mul_le_mul' le_rfl (L.hOneBound_5 j μ)
      _ = indicatorMin L.a (depInProof_20 L.a B e) e' μ := mul_one _
      _ ≤ _ := APosCoeCastSuccTheory.indicatorMinLeToNNReal _ _ _ _
  · refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
    · by_cases hμ : μ ∈ depInProof_20 (L.a : ℝ) B e
      · by_cases hj : j < L.polynomialInProof_4
        · simp only [depIndicator, Set.indicator_apply, if_pos hμ, if_pos hj]
          refine Real.toNNReal_le_toNNReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)))
          rw [APosCoeCastSuccTheory.pderivEqMatrixZMod]
          linarith
        · simp [depIndicator, Set.indicator_apply, hμ, hj]
      · simp [depIndicator, Set.indicator_apply, hμ]
    · by_cases hμ : μ ∈ depInProof_20 (L.a : ℝ) B e
      · by_cases hj1 : j + 1 < L.polynomialInProof_4
        · have hj : j < L.polynomialInProof_4 := by omega
          simp only [depIndicator, Set.indicator_apply, if_pos hμ, if_pos hj, if_pos hj1]
          apply Real.toNNReal_le_toNNReal
          have hB' : μ ∈ B := hμ.1.1
          have hhi : μ ∉ artinLSeries_5 (L.a    : ℝ) := hμ.1.2
          have hb1 : L.b j μ = 1 :=      by rw [hB.2 j μ hhi, if_pos ⟨hj, hB'⟩]
          have dirInProof_10 := L.hAddBound_12 j μ
          rw [hb1] at dirInProof_10
          have hc : (1 : ℝ) + (L.c (j    + 1) μ : ℝ) ≤ (L.c j μ : ℝ) := by exact_mod_cast dirInProof_10
          have hlt : μ < 0.76 * (L.a     : ℝ) := by
            simp only [artinLSeries_5, Set.mem_setOf_eq, not_le] at hhi
            exact hhi
          have ha : (0 : ℝ) < L.a :=     L.a_pos
          have hg : continuousLinearMapProj_3 (L.a : ℝ) e μ ≤ 3 * L.a := by
            refine max_le (by positivity) ?_
            have := abs_nonneg ((L.a     : ℝ) - e * μ)
            linarith
          rw [APosCoeCastSuccTheory.pderivEqMatrixZMod]
          nlinarith
        · simp [depIndicator, Set.indicator_apply, hμ, hj1]
      · simp [depIndicator, Set.indicator_apply, hμ]

end ArtinLSeries.IndicatorProfiles
