import P.ArithmeticMiyaokaYau.SmoothCurveCharts.EvalLeRoots

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct

namespace transcendentalIsAlgebraic
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

def expBound (σ : E →+* ℂ) (t w a : K) (R : ℝ) (T : ℂ) : ℝ≥0∞ :=
  ∑' χ : {χ : EmbeddingInProof K σ // χ.1 t = T}, ‖χ.1.1 w‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1.1 a)

lemma measurableLtTop (evalEqPow : CMFieldPropertiesCentreSmoothCurve_2) (hK : IsFunctionFieldImpl E K) (σ : E →+* ℂ) (d : Derivation E K K) (t : K)
    (ht : Transcendental E t) (hD : ∀ u, D E K u = d u • D E K t) (a : K) (R : ℝ) :
    Measurable (expBound σ t (d a) a R) ∧ ∫⁻ T, expBound σ t (d a) a R T < ⊤ := by
  by_cases hda : d a = 0
  · have h0 : expBound σ t (d a) a R = 0 := by
      funext T; simp [expBound, hda]
    rw [h0]; exact ⟨measurable_zero, by simp⟩
  · obtain ⟨hmeas, hle⟩ := evalEqPow.integralInProof_15 E K hK σ t a (d a) ((Metric.closedBall (0 : ℂ) R).indicator 1)
      (expBound σ t (d a) a R) ht hda (hD a) (measurable_one.indicator measurableSet_closedBall) (fun T => rfl)
    refine ⟨hmeas, hle.trans_lt ?_⟩
    rw [lintegral_indicator_one measurableSet_closedBall]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_closedBall_lt_top

lemma normBoundInProof_186 (evalEqPow : CMFieldPropertiesCentreSmoothCurve_2) (hK : IsFunctionFieldImpl E K) (σ : E →+* ℂ) (d : Derivation E K K) (t : K) (m : ℕ)
    (ht : Transcendental E t) (hD : ∀ u, D E K u = d u • D E K t) (hm : 0 < m) (φ : K)
    (hφ : ∀ W : ValuationSubring K, Over E W → φ • power E m (D E K t) ∈ pluriformsOn E m (W : Set K))
    (u : K) (hu : Transcendental E u) :
    ∃ (G : EmbeddingInProof K σ → ℝ≥0∞) (F : ℂ → ℝ≥0∞), Measurable F ∧ ∫⁻ T, F T < ⊤ ∧
      (∀ T, ∑' χ : {χ : EmbeddingInProof K σ // χ.1 t = T}, G χ.1 = F T) ∧
      ∀ χ : EmbeddingInProof K σ, ‖χ.1 u‖ ≤ 1 → ‖χ.1 φ‖ₑ ^ (2 / m : ℝ) ≤ G χ := by
  obtain ⟨c, hc⟩ := chartImpl evalEqPow hK d t m hD φ hφ u hu
  obtain ⟨C, R, hC, hbound⟩ := evalLeRoots σ d m hm φ u c.support (fun i => (i : K)) (fun i => (c i : K))
    (fun i _ => i.2) (fun i _ => (c i).2) hc
  have hw := fun i : existsCharZeroIsAlgClosed_2 E u => measurableLtTop evalEqPow hK σ d t ht hD (i : K) R
  refine ⟨fun χ => C * ∑ i ∈ c.support,
      ‖χ.1 (d (i : K))‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1 (i : K)),
    fun T => C * ∑ i ∈ c.support, expBound σ t (d (i : K)) (i : K) R T, ?_, ?_, ?_, hbound⟩
  · exact (Finset.measurable_sum _ fun i _ => (hw i).1).const_mul C
  · rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (hw i).1),
      lintegral_finsetSum _ (fun i _ => (hw i).1)]
    exact ENNReal.mul_lt_top hC (ENNReal.sum_lt_top.2 fun i _ => (hw i).2)
  · intro T
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
    rfl

end transcendentalIsAlgebraic

open transcendentalIsAlgebraic in
theorem transcendentalIsAlgebraic : IntegralPointsIntegralCondition_4 := by
  intro evalEqPow E K _ _ _ _ hK d t m ht hd1Impl hD hm σ φ hφ
  have hti : Transcendental E t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.1 h)
  obtain ⟨submonoidInProof, hcoordEach, hF1Impl, hI1, hs1, hb1⟩ := normBoundInProof_186 evalEqPow hK σ d t m ht hD hm φ hφ t ht
  obtain ⟨G2, NumberFieldLamCondition, hMap_2, hI2, hs2Impl, hb2⟩ := normBoundInProof_186 evalEqPow hK σ d t m ht hD hm φ hφ t⁻¹ hti
  have hptImpl : ∀ T, (∑' χ : {χ : EmbeddingInProof K σ // χ.1 t = T}, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ)) ≤ hcoordEach T + NumberFieldLamCondition T := by
    intro T
    rw [← hs1, ← hs2Impl, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun χ => ?_
    rcases le_or_gt ‖χ.1.1 t‖ 1 with h | h
    · exact (hb1 χ.1 h).trans le_self_add
    · have h' : ‖χ.1.1 t⁻¹‖ ≤ 1 := by
        rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ h.le
      exact (hb2 χ.1 h').trans le_add_self
  calc embeddingInProof σ m φ t = ∫⁻ T : ℂ, ∑' χ : {χ : EmbeddingInProof K σ // χ.1 t = T}, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := rfl
    _ ≤ ∫⁻ T, hcoordEach T + NumberFieldLamCondition T := lintegral_mono hptImpl
    _ = (∫⁻ T, hcoordEach T) + ∫⁻ T, NumberFieldLamCondition T := lintegral_add_left hF1Impl _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hI1, hI2⟩

end Arithmetic.Parshin.SchemeSetting
