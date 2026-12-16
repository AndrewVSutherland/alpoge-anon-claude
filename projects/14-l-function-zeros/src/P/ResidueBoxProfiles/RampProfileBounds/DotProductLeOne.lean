module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.DotProduct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2.MeasurableCeilMeasurableOfTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.CutOutInWeightImpl.matrixInProof_102

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem measurableOfApply_2 (P : MatrixInProof) (h η : ℝ) (j : ℕ) : Measurable (P.of_applyInProof h η j) := by
  unfold MatrixInProof.of_applyInProof
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem ofApplyLeENNReal (P : MatrixInProof) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.of_applyInProof h η j μ ≤ B := by
  unfold MatrixInProof.of_applyInProof; split_ifs
  · exact hB _ _
  · exact zero_le

private theorem measurableConditionOfApply_5 (P : MatrixInProof) (m : ℕ) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B)
    (hanti : ∀ j k, P (j + 1) k ≤ P j k) (hz : ∀ j k, m ≤ j → P j k = 0) :
    ZeroFreeHalfPlane.MeasurableCondition m (P.of_applyInProof h η) := by
  refine ⟨measurableOfApply_2 P h η, ⟨B, ofApplyLeENNReal P B hB⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold MatrixInProof.of_applyInProof; split_ifs
    · exact hanti _ _
    · exact le_refl _
  · funext μ
    simp only [MatrixInProof.of_applyInProof, Pi.zero_apply, hz _ _ hj, ite_self]

private theorem oneBound_51 (i j : ℕ) (k : ℤ) : RampProfiles.logbPrimeSmul r η k₀ i j k ≤ 1 := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact Real.toNNReal_le_one.mpr (by linarith)

private theorem valueEqZero_710 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    RampProfiles.logbPrimeSmul r η k₀ i j k = 0 := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  have h0 : 1 - ((i : ℝ) + j) / r ≤ 0 := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [sub_nonpos, le_div_iff₀ hr']
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  split_ifs <;> first
      | rfl
      | exact Real.toNNReal_eq_zero.mpr h0
      | (exfalso; omega)

private theorem addBound_260 (i j : ℕ) (k : ℤ) :
    RampProfiles.logbPrimeSmul r η k₀ i (j + 1) k ≤ RampProfiles.logbPrimeSmul r η k₀ i j k := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact Real.toNNReal_le_toNNReal (by push_cast; gcongr; linarith)

private theorem matrixLeOne_4 (i j : ℕ) (k : ℤ) : matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k ≤ 1 := by
  unfold matrixInProof_86
  split_ifs <;> first
      | exact oneBound_51 i j k
      | exact le_refl _
      | exact zero_le

private theorem countablePolynomialLeMul (i j : ℕ) (k : ℤ) :
    countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k ≤ 2 * (r : ℝ≥0) := by
  unfold countablePolynomial
  split_ifs
  · calc (r : ℝ≥0) * RampProfiles.logbPrimeSmul r η k₀ i j k ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (oneBound_51 i j k) zero_le
      _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
  · exact_mod_cast Nat.sub_le (2 * r) j
  · exact zero_le
  · exact zero_le

private theorem matrixEqZero_93 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k = 0 := by
  unfold matrixInProof_86
  split_ifs <;> first
      | rfl
      | exact valueEqZero_710 hr i hj k
      | (exfalso; omega)

private theorem countablePolynomialEqZero (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k = 0 := by
  unfold countablePolynomial
  split_ifs <;> first
      | rfl
      | rw [valueEqZero_710 hr i hj k, mul_zero]
      | (exfalso; omega)

private theorem matrixBound_161 (i j : ℕ) (k : ℤ) :
    matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) (j + 1) k ≤ matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k := by
  unfold matrixInProof_86
  split_ifs <;> first
      | exact addBound_260 i j k
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)

private theorem countablePolynomialBound (i j : ℕ) (k : ℤ) :
    countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) (j + 1) k ≤ countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k := by
  unfold countablePolynomial
  split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (addBound_260 i j k) zero_le
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact_mod_cast (by omega : 2 * r - (j + 1) ≤ 2 * r - j)

private theorem matrixLeOne_11 (i l j : ℕ) (k : ℤ) : matrixInProof_102.matrixInProof_329 h η β r k₀ i l j k ≤ 1 := by
  unfold matrixInProof_102.matrixInProof_329
  refine div_le_one_of_le₀ ?_ zero_le
  calc ((artinLSeriesCutOutInWeight β r - l : ℕ) : ℝ≥0) * matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k
        + countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k
      ≤ ((artinLSeriesCutOutInWeight β r - l : ℕ) : ℝ≥0) * 1 + 2 * (r : ℝ≥0) :=
        add_le_add (mul_le_mul_of_nonneg_left (matrixLeOne_4 i j k) zero_le) (countablePolynomialLeMul i j k)
    _ = ((artinLSeriesCutOutInWeight β r - l : ℕ) : ℝ≥0) + 2 * r := by rw [mul_one]

private theorem matrixBound_240 (i l j : ℕ) (k : ℤ) :
    matrixInProof_102.matrixInProof_329 h η β r k₀ i l (j + 1) k ≤ matrixInProof_102.matrixInProof_329 h η β r k₀ i l j k := by
  unfold matrixInProof_102.matrixInProof_329
  refine div_le_div_of_nonneg_right ?_ zero_le
  exact add_le_add (mul_le_mul_of_nonneg_left (matrixBound_161 i j k) zero_le) (countablePolynomialBound i j k)

private theorem matrixEqZero_174 (hr : 0 < r) (i l : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    matrixInProof_102.matrixInProof_329 h η β r k₀ i l j k = 0 := by
  unfold matrixInProof_102.matrixInProof_329
  rw [matrixEqZero_93 hr i hj k, countablePolynomialEqZero hr i hj k, mul_zero, zero_add, zero_div]

theorem measurableConditionDotProduct {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {n : ℕ} (hrn : r ≤ n) (i l : ℕ) :
    ZeroFreeHalfPlane.MeasurableCondition n (dotProductInProof h η β r k₀ i l) := by
  have hr : 0 < r := hN.hOneLeR
  exact measurableConditionOfApply_5 _ n 1 (matrixLeOne_11 i l) (matrixBound_240 i l)
    (fun j k hj => matrixEqZero_174 hr i l (le_trans hrn hj) k)

theorem dotProductLeOne {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i l m : ℕ) (μ : ℝ) :
    dotProductInProof h η β r k₀ i l m μ ≤ 1 := by
  exact ofApplyLeENNReal _ 1 (matrixLeOne_11 i l) m μ

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2.MeasurableCeilMeasurableOfTheory
