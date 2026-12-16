module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

namespace ToNNRealOneToNNRealLeToNNRealTheory

theorem maxLeMul_2 {A b μ : ℝ} (hAb : 0 ≤ A * b) :
    max 0 (6 * min (A * b) μ - 3 * A * b - 2 * μ) ≤ A * b := by
  apply max_le hAb
  rcases le_total (A * b) μ with hm | hm
  · rw [min_eq_left hm]; linarith
  · rw [min_eq_right hm]; linarith

theorem minLeSub {A b₁ b₂ μ : ℝ} (hA : 0 ≤ A) (hb : b₁ ≤ b₂) :
    |max 0 (6 * min (A * b₂) μ - 3 * A * b₂ - 2 * μ) - max 0 (6 * min (A * b₁) μ - 3 * A * b₁ - 2 * μ)|
      ≤ 3 * A * (b₂ - b₁) := by
  have hAb : A * b₁ ≤ A * b₂ := mul_le_mul_of_nonneg_left hb hA
  rw [abs_le]
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

theorem valuePos_94 (hh : 0 < h) : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity

theorem unfoldLt_2 (hr : 1 ≤ r) : (0 : ℝ) < artinLSeriesCutOutInWeight_2 β r := by
  have : 0 < artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; omega
  exact_mod_cast this

theorem valuePos_166 (hh : 0 < h) (k : ℤ) : 0 < measureUnitAddTorus h η k := mul_pos hh (Real.exp_pos _)

theorem cexpNonneg (hN : PowBoundAddBoundLamSqLeData h η β r k₀) : 0 ≤ cexpInProof_2 β r := by
  have := hN.hLe_12
  unfold cexpInProof_2
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)

theorem mulBoundInProof_71 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) (μ : ℝ) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) : maxMin_4 h β r b₁ (r * b₁) l μ ≤ maxMin_4 h β r b₂ (r * b₂) l μ := by
  have ha := valuePos_94 hh
  have hD : 0 < 3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (unfoldLt_2 hr)
  have hl' : (l : ℝ) ≤ artinLSeriesCutOutInWeight β r := by exact_mod_cast hl
  have hAlgebraMapNeZero : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hT := minLeSub (μ := μ) ha.le hb
  rw [abs_le] at hT
  unfold maxMin_4
  refine div_le_div_of_nonneg_right ?_ hD.le
  generalize max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b₁) μ - 3 * artinLSeriesCutOutInWeight_3 h * b₁ - 2 * μ) = T₁ at hT ⊢
  generalize max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b₂) μ - 3 * artinLSeriesCutOutInWeight_3 h * b₂ - 2 * μ) = T₂ at hT ⊢
  obtain ⟨coefficientNormInProof, hT2Impl⟩ := hT
  have h1 : 0 ≤ (T₂ - T₁ + 3 * artinLSeriesCutOutInWeight_3 h * (b₂ - b₁)) * (((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l) + (artinLSeriesCutOutInWeight β r : ℝ) / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (3 * artinLSeriesCutOutInWeight_3 h * (b₂ - b₁) - (T₂ - T₁)) * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l)) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ artinLSeriesCutOutInWeight_3 h * r * (b₂ - b₁) := mul_nonneg (mul_nonneg ha.le hr0) (by linarith)
  linarith

theorem mulLeOne_5 (hh : 0 < h) (hr : 1 ≤ r) (l : ℕ) (μ : ℝ) {b : ℝ} (hb0Impl : 0 ≤ b) (hb1 : b ≤ 1) :
    maxMin_4 h β r b (r * b) l μ ≤ 1 := by
  have ha := valuePos_94 hh
  have hD : 0 < 3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (unfoldLt_2 hr)
  have hT := maxLeMul_2 (μ := μ) (mul_nonneg ha.le hb0Impl)
  have hT0Impl := le_max_left (0 : ℝ) (6 * min (artinLSeriesCutOutInWeight_3 h * b) μ - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * μ)
  have hErrEqMulLeMulOfNonnegRight : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  have hR0Impl : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hAlgebraMapNeZero : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold maxMin_4
  rw [div_le_one hD, hErrEqMulLeMulOfNonnegRight]
  generalize max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) μ - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * μ) = T at hT hT0Impl ⊢
  have e1 : T * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l) ≤ T * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) hT0Impl
  have e2 : T * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) ≤ artinLSeriesCutOutInWeight_3 h * b * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have e3Impl : 0 ≤ artinLSeriesCutOutInWeight_3 h * r * (1 - b) := mul_nonneg (mul_nonneg ha.le hr0) (by linarith)
  have e4 : 0 ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight β r * (1 - b) := mul_nonneg (mul_nonneg ha.le hR0Impl) (by linarith)
  have e5 : 0 ≤ artinLSeriesCutOutInWeight_3 h * r := mul_nonneg ha.le hr0
  have e6 : 0 ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight β r := mul_nonneg ha.le hR0Impl
  linarith

theorem mulNonneg_9 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) (μ : ℝ) {b : ℝ} (hb0Impl : 0 ≤ b) :
    0 ≤ maxMin_4 h β r b (r * b) l μ := by
  have ha := valuePos_94 hh
  have hD : 0 < 3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (unfoldLt_2 hr)
  have hT := maxLeMul_2 (μ := μ) (mul_nonneg ha.le hb0Impl)
  have hT0Impl := le_max_left (0 : ℝ) (6 * min (artinLSeriesCutOutInWeight_3 h * b) μ - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * μ)
  have hl' : (l : ℝ) ≤ artinLSeriesCutOutInWeight β r := by exact_mod_cast hl
  have hR0Impl : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  unfold maxMin_4
  refine div_nonneg ?_ hD.le
  generalize max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) μ - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * μ) = T at hT hT0Impl ⊢
  have e1 : 0 ≤ T * ((artinLSeriesCutOutInWeight β r : ℝ) - l) := mul_nonneg hT0Impl (by linarith)
  have e2 : T * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) ≤ artinLSeriesCutOutInWeight_3 h * b * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have e3Impl : 0 ≤ artinLSeriesCutOutInWeight_3 h * r * b := mul_nonneg (mul_nonneg ha.le hr0) hb0Impl
  have e4 : 0 ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight β r * b := mul_nonneg (mul_nonneg ha.le hR0Impl) hb0Impl
  linarith

theorem valueEqZero_323 (l : ℕ) {μ : ℝ} (hμ : 0 < μ) : maxMin_4 h β r 0 0 l μ = 0 := by
  have hm : max (0 : ℝ) (6 * min (artinLSeriesCutOutInWeight_3 h * 0) μ - 3 * artinLSeriesCutOutInWeight_3 h * 0 - 2 * μ) = 0 := by
    simp only [mul_zero, min_eq_left hμ.le, sub_zero, zero_sub]
    exact max_eq_left (by linarith)
  unfold maxMin_4
  rw [hm]
  simp

theorem mulEqToNNReal (ω : MatrixInProof) (l j : ℕ) (k : ℤ) :
    matrixInProof_201 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k =
      Real.toNNReal (maxMin_4 h β r (ω j k) (r * ω j k) l (measureUnitAddTorus h η k)) := by
  simp only [matrixInProof_201, NNReal.coe_mul, NNReal.coe_natCast]

theorem submoduleMatrixEqToNNReal (ω : MatrixInProof) (l j : ℕ) (k : ℤ) :
    submoduleMatrix_50 h η β r ω l j k = Real.toNNReal (maxMin_4 h β r (ω j k) (r * ω j k) l (measureUnitAddTorus h η k)) :=
  mulEqToNNReal ω l j k

theorem toNNRealBound_9 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) (μ : ℝ) {x y : ℝ≥0} (hxy : x ≤ y) :
    Real.toNNReal (maxMin_4 h β r x (r * x) l μ) ≤ Real.toNNReal (maxMin_4 h β r y (r * y) l μ) :=
  Real.toNNReal_le_toNNReal (mulBoundInProof_71 hh hr hl μ (by exact_mod_cast hxy))

theorem toNNRealLeOne_6 (hh : 0 < h) (hr : 1 ≤ r) (l : ℕ) (μ : ℝ) {x : ℝ≥0} (hx : x ≤ 1) :
    Real.toNNReal (maxMin_4 h β r x (r * x) l μ) ≤ 1 :=
  calc _ ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal (mulLeOne_5 hh hr l μ (NNReal.coe_nonneg x) (by exact_mod_cast hx))
    _ = 1 := Real.toNNReal_one

theorem toNNRealEqZero_5 (hh : 0 < h) (l : ℕ) (k : ℤ) :
    Real.toNNReal (maxMin_4 h β r ((0 : ℝ≥0) : ℝ) (r * ((0 : ℝ≥0) : ℝ)) l (measureUnitAddTorus h η k)) = 0 := by
  rw [NNReal.coe_zero, mul_zero, valueEqZero_323 l (valuePos_166 hh k), Real.toNNReal_zero]

end ToNNRealOneToNNRealLeToNNRealTheory

end ArtinLSeries.CutOutInWeightImpl

