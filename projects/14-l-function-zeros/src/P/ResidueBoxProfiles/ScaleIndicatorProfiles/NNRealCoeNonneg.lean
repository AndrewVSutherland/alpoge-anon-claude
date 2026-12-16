module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.CoeZeroMeasurableSetTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem measurableCondition_2 {polynomialInProof_4 : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : ZeroFreeHalfPlane.MeasurableCondition polynomialInProof_4 b) (hAdjoinMembership : polynomialInProof_4 ≤ n) (t : ℝ≥0) :
    ZeroFreeHalfPlane.MeasurableCondition n (t • b) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := hb
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) zero_le'
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha m μ) zero_le'
  · simp only [Pi.smul_apply]
    rw [hz m (hAdjoinMembership.trans hm'), _root_.smul_zero]

theorem valueNonneg_241 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ toFunInvFun_3 a b j μ := le_max_left _ _

theorem mulBoundInProof_150 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : toFunInvFun_3 a b j μ ≤ 3 * a * b j μ := by
  unfold toFunInvFun_3
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

theorem maxMin_13 {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) (μ : ℝ) :
    |max 0 (6 * min (a * x) μ - 3 * a * x - 2 * μ) - max 0 (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
  have hax : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have hlinImpl : |(6 * min (a * x) μ - 3 * a * x - 2 * μ) - (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
    rw [abs_le]
    rcases min_cases (a * x) μ with ⟨h1, h1Impl⟩ | ⟨h1, h1Impl⟩ <;>
      rcases min_cases (a * y) μ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> constructor <;> linarith
  calc _ = |max (6 * min (a * x) μ - 3 * a * x - 2 * μ) 0 - max (6 * min (a * y) μ - 3 * a * y - 2 * μ) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ _ := abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := hlinImpl

theorem addBound_353 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) {j j' : ℕ} {μ : ℝ} (hb : b j' μ ≤ b j μ) {ρ : ℝ}
    (hρ : |ρ| ≤ r / 2) :
    3 * a * r * (b j' μ : ℝ) / 2 + toFunInvFun_3 a b j' μ * ρ ≤ 3 * a * r * (b j μ : ℝ) / 2 + toFunInvFun_3 a b j μ * ρ := by
  have hb' : (b j' μ : ℝ) ≤ b j μ := by exact_mod_cast hb
  have h := maxMin_13 ha hb' μ
  have hpos : 0 ≤ 3 * a * ((b j μ : ℝ) - b j' μ) := mul_nonneg (by positivity) (by linarith)
  have hm : (toFunInvFun_3 a b j' μ - toFunInvFun_3 a b j μ) * ρ ≤ 3 * a * ((b j μ : ℝ) - b j' μ) * (r / 2) := by
    calc _ ≤ |(toFunInvFun_3 a b j' μ - toFunInvFun_3 a b j μ) * ρ| := le_abs_self _
      _ = |toFunInvFun_3 a b j' μ - toFunInvFun_3 a b j μ| * |ρ| := abs_mul _ _
      _ ≤ _ := mul_le_mul h hρ (abs_nonneg _) hpos
  nlinarith

theorem matrixZModBound_3 (i : Fin (r + 1)) : |ProjectiveLineCones.matrixZMod r i| ≤ r / 2 := by
  unfold ProjectiveLineCones.matrixZMod
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

theorem pderivEqMatrixZMod (i : Fin r) : ProjectiveLineCones.matrixZMod r i.succ = ProjectiveLineCones.matrixZMod r i.castSucc - 1 := by
  unfold ProjectiveLineCones.matrixZMod
  simp only [Fin.val_succ, Fin.coe_castSucc]
  push_cast
  ring

theorem nNRealCoeNonneg_2 (L : PolynomialAPosMeasurableCondition p n) : MeasurableConditionCondition n (indicatorMatrixZMod r L.a L.b L.c) := by
  obtain ⟨hbmImpl, ⟨BbImpl, hBBound_6⟩, hba, hbz⟩ := L.measurableConditionPolynomial_2
  obtain ⟨hcmImpl, ⟨Bc, hBc⟩, hca, hcz⟩ := L.measurableConditionPolynomial
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (Bc + r / 2) + 6 * L.a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · have hb := hbmImpl m
    have hc := hcmImpl m
    refine Measurable.indicator ?_ (measurableSet_Ici : MeasurableSet (Set.Ici (0.76 * (L.a : ℝ))))
    unfold toFunInvFun_3
    fun_prop
  · simp only [indicatorMatrixZMod, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c m μ : ℝ) ≤ Bc := by exact_mod_cast hBc m μ
      have hb1 : (L.b m μ : ℝ) ≤ 1 := by exact_mod_cast L.hOneBound_5 m μ
      have hb0Impl : (0 : ℝ) ≤ L.b m μ := NNReal.coe_nonneg _
      have hg0 := valueNonneg_241 (L.a : ℝ) L.b m μ
      have hg := mulBoundInProof_150 ha L.b m μ
      have hρ := (abs_le.mp (matrixZModBound_3 (r := r) i)).2
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h1 : toFunInvFun_3 L.a L.b m μ * ProjectiveLineCones.matrixZMod r i ≤ toFunInvFun_3 L.a L.b m μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
      have h2 : toFunInvFun_3 L.a L.b m μ * (r / 2) ≤ 3 * L.a * (r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * Bc := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b m μ ≤ L.a * r * 1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      linarith
    · exact zero_le'
  · simp only [indicatorMatrixZMod, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hcf : (L.b m μ : ℝ) + L.c (m + 1) μ ≤ L.c m μ := by exact_mod_cast L.hAddBound_12 m μ
      have hb0Impl : (0 : ℝ) ≤ L.b m μ := NNReal.coe_nonneg _
      have h := addBound_353 (r := r) ha L.b (hba m μ) (matrixZModBound_3 i)
      nlinarith
    · exact le_refl _
  · funext μ
    have hb0Impl : L.b m μ = 0 := by simp [hbz m (L.hPolynomialLeN.trans hm)]
    have hc0 : L.c m μ = 0 := by simp [hcz m (L.hPolynomialLeN.trans hm)]
    have hg : toFunInvFun_3 L.a L.b m μ = 0 := by
      unfold toFunInvFun_3
      rw [hb0Impl]
      simp only [NNReal.coe_zero, mul_zero, sub_zero]
      apply max_eq_left
      have := min_le_left (0 : ℝ) μ
      have := min_le_right (0 : ℝ) μ
      linarith
    simp only [indicatorMatrixZMod, Set.indicator, Pi.zero_apply]
    rw [hg, hb0Impl, hc0]
    simp

theorem nNRealCoeNonneg_4 (L : PolynomialAPosMeasurableCondition p n) : CastSuccSuccCondition p (indicatorMatrixZMod r L.a L.b L.c) := by
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [indicatorMatrixZMod, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      rw [pderivEqMatrixZMod]
      have := valueNonneg_241 (L.a : ℝ) L.b j μ
      nlinarith
    · exact le_refl _
  · simp only [indicatorMatrixZMod, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      rw [pderivEqMatrixZMod]
      have hcf : (L.b j μ : ℝ) + L.c (j + 1) μ ≤ L.c j μ := by exact_mod_cast L.hAddBound_12 j μ
      have hb := L.measurableConditionPolynomial_2.2.2.1 j μ
      have h := addBound_353 (r := r) ha L.b hb (matrixZModBound_3 i.castSucc)
      have hg := mulBoundInProof_150 ha L.b j μ
      have h3 : 3 * (L.a : ℝ) * ((L.b j μ : ℝ) + L.c (j + 1) μ) ≤ 3 * L.a * L.c j μ :=
        mul_le_mul_of_nonneg_left hcf (by positivity)
      nlinarith
    · exact le_refl _

end ArtinLSeries.IndicatorProfiles.CoeZeroMeasurableSetTheory
