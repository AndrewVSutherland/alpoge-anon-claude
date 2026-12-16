import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_7.DivLtTopMapLinearMapAddHaarEqSmulTheory

open Arithmetic.Hyperbolic

variable {n : ℕ}

private def mixedSpaceEuclidean (n : ℕ) (ζ : ℂ) : Space n →ₗ[ℝ] Space n :=
  ((ζ • LinearMap.id : Space n →ₗ[ℂ] Space n)).restrictScalars ℝ

private lemma arithmeticHyperbolicEq_5 (ζ : ℂ) (x : Space n) : mixedSpaceEuclidean n ζ x = ζ • x := rfl

private lemma linearMapEqNormSq (ζ : ℂ) : LinearMap.det (mixedSpaceEuclidean n ζ) = Complex.normSq ζ ^ n := by
  rw [mixedSpaceEuclidean, LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one, map_pow,
    Algebra.norm_complex_eq]
  simp

private lemma ballBound_14 {F : Space n → ℝ≥0∞} (hF : Measurable F) {ζ : ℂ}
    (h1 : 1 / 2 < ‖ζ‖) (h2 : ‖ζ‖ < 1) :
    ∫⁻ y in ball (0 : Space n) 1, F y ≤ ∫⁻ x in ball (0 : Space n) 2, F (ζ • x) := by
  have hζ : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; norm_num at h1
  have hpos : 0 < Complex.normSq ζ := Complex.normSq_pos.mpr hζ
  have hdetImpl : LinearMap.det (mixedSpaceEuclidean n ζ) ≠ 0 := by
    rw [linearMapEqNormSq]; positivity
  have hmapImpl := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Space n)) hdetImpl
  have hmeas : Measurable (mixedSpaceEuclidean n ζ) :=
    (LinearMap.continuous_of_finiteDimensional (mixedSpaceEuclidean n ζ)).measurable
  have key : ∫⁻ x, (ball (0 : Space n) 1).indicator F (mixedSpaceEuclidean n ζ x) =
      ENNReal.ofReal |(LinearMap.det (mixedSpaceEuclidean n ζ))⁻¹| * ∫⁻ y in ball (0 : Space n) 1, F y := by
    rw [← lintegral_map (hF.indicator measurableSet_ball) hmeas, hmapImpl, lintegral_smul_measure,
      lintegral_indicator measurableSet_ball, smul_eq_mul]
  rw [linearMapEqNormSq] at key
  set d : ℝ := Complex.normSq ζ ^ n with hd
  have hd0Impl : 0 < d := by positivity
  have hd1Impl : d ≤ 1 := by
    rw [hd]
    apply pow_le_one₀ hpos.le
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ζ]
  have hJImpl : ∫⁻ x, (ball (0 : Space n) 1).indicator F (mixedSpaceEuclidean n ζ x) ≤
      ∫⁻ x in ball (0 : Space n) 2, F (ζ • x) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : ζ • x ∈ ball (0 : Space n) 1
    · have hx2 : x ∈ ball (0 : Space n) 2 := by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [norm_smul] at hx
        nlinarith [norm_nonneg x]
      rw [arithmeticHyperbolicEq_5, indicator_of_mem hx, indicator_of_mem hx2]
    · rw [arithmeticHyperbolicEq_5, indicator_of_notMem hx]
      exact bot_le
  have habs : |d⁻¹| = d⁻¹ := abs_of_pos (inv_pos.mpr hd0Impl)
  rw [habs] at key
  calc ∫⁻ y in ball (0 : Space n) 1, F y
      = ENNReal.ofReal d * (ENNReal.ofReal d⁻¹ * ∫⁻ y in ball (0 : Space n) 1, F y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hd0Impl.le, mul_inv_cancel₀ hd0Impl.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ 1 * ∫⁻ x in ball (0 : Space n) 2, F (ζ • x) := by
        rw [← key]
        gcongr
        exact ENNReal.ofReal_le_one.mpr hd1Impl
    _ = _ := one_mul _

theorem ballLeMul_2 (n : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (F : Space n → ℝ≥0∞) (B : ℝ≥0∞),
    Measurable F → (∀ x ∈ ball (0 : Space n) 2, ∫⁻ ζ in ball (0 : ℂ) 1, F (ζ • x) ≤ B) →
      ∫⁻ y in ball (0 : Space n) 1, F y ≤ K * B := by
  set A : Set ℂ := ball (0 : ℂ) 1 ∩ (closedBall (0 : ℂ) (1 / 2))ᶜ with hA
  have hPrimrecSuccEqZero_5 : IsOpen A := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have isCoprimeAlgebraMap_2 : MeasurableSet A := hPrimrecSuccEqZero_5.measurableSet
  have hAsub : A ⊆ ball (0 : ℂ) 1 := inter_subset_left
  have hA0Impl : volume A ≠ 0 := by
    refine hPrimrecSuccEqZero_5.measure_ne_zero volume ⟨(3 / 4 : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff]; norm_num
    · rw [mem_compl_iff, mem_closedBall_zero_iff]; norm_num
  have hAtop : volume A ≠ ⊤ :=
    ((measure_mono hAsub).trans_lt measure_ball_lt_top).ne
  refine ⟨volume (ball (0 : Space n) 2) / volume A, (ENNReal.div_lt_top measure_ball_lt_top.ne hA0Impl).ne,
    fun F B hF hB => ?_⟩
  have hmeas : Measurable (Function.uncurry fun (ζ : ℂ) (x : Space n) => F (ζ • x)) :=
    hF.comp (continuous_fst.smul continuous_snd).measurable
  have h1 : (∫⁻ y in ball (0 : Space n) 1, F y) * volume A ≤ volume (ball (0 : Space n) 2) * B := by
    calc (∫⁻ y in ball (0 : Space n) 1, F y) * volume A
        = ∫⁻ _ in A, ∫⁻ y in ball (0 : Space n) 1, F y := (setLIntegral_const A _).symm
      _ ≤ ∫⁻ ζ in A, ∫⁻ x in ball (0 : Space n) 2, F (ζ • x) := by
          refine setLIntegral_mono' isCoprimeAlgebraMap_2 fun ζ hζ => ballBound_14 hF ?_ ?_
          · have := hζ.2
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at this
            exact this
          · exact mem_ball_zero_iff.mp hζ.1
      _ = ∫⁻ x in ball (0 : Space n) 2, ∫⁻ ζ in A, F (ζ • x) :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ ≤ ∫⁻ _ in ball (0 : Space n) 2, B :=
          setLIntegral_mono' measurableSet_ball fun x hx => (lintegral_mono_set hAsub).trans (hB x hx)
      _ = volume (ball (0 : Space n) 2) * B := by rw [setLIntegral_const, mul_comm]
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hA0Impl) (Or.inl hAtop)] at h1
  rwa [ENNReal.mul_div_right_comm] at h1

end Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_7.DivLtTopMapLinearMapAddHaarEqSmulTheory
