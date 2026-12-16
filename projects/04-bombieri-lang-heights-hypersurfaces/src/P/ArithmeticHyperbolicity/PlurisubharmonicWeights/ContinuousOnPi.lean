import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.PtsLeEval
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.ExistsIsRelPrimePderiv
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.FieldGt
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ContDiffAtEqDeriv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic

theorem continuousOnPi : ArithmeticHyperbolicCondition_2 := by
  intro hL hG fderivInProof_19 hclosedInProof_3 N n C δ φ hφ
  refine ⟨⟨fun y => IsSelfAdjointImStarDotProductMulTheory_2.existsIsRelPrimePderiv fun V => C.natDegreeIdentity δ φ y V, ?_, fun y hy => ?_⟩, ?_, fun X B z hX hB hF =>
    ContDiffAtProdNormSqTheory_2.contDiffAtEqDeriv_2 hL fderivInProof_19 C δ hφ X B z hX hB hF, fun X B hX hB hF => ?_⟩
  · refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    have h := fun V => IsSelfAdjointImStarDotProductMulTheory_2.continuousOnGtDeriv C δ hφ V
    unfold IsSelfAdjointImStarDotProductMulTheory_2.existsIsRelPrimePderiv
    fun_prop (disch := assumption)
  · obtain ⟨A, hA, hform⟩ := IsSelfAdjointImStarDotProductMulTheory_2.isHermitianEqDistBound hL fderivInProof_19 C δ hφ hy
    have hq : Matrix.of (IsSelfAdjointImStarDotProductMulTheory_2.existsIsRelPrimePderiv fun V => C.natDegreeIdentity δ φ y V) = A := by
      rw [← IsSelfAdjointImStarDotProductMulTheory_2.matrixEqA hA]; congr 2; funext V; exact hform V
    refine ⟨?_, fun V => ?_⟩
    · show (Matrix.of (IsSelfAdjointImStarDotProductMulTheory_2.existsIsRelPrimePderiv fun V => C.natDegreeIdentity δ φ y V)).IsHermitian
      rw [hq]; exact hA
    · show C.natDegreeIdentity δ φ y V = distBound_4 (Matrix.of (IsSelfAdjointImStarDotProductMulTheory_2.existsIsRelPrimePderiv fun V => C.natDegreeIdentity δ φ y V)) V
      rw [hq, hform]
  · obtain ⟨b, hb⟩ := FderivSndContDiffOnSuccIffFderivOfTheory_2.ptsLeEval hL fderivInProof_19 hclosedInProof_3 C hφ
    have hbbImpl : b ≤ |b| + |1 + δ| * |b| + |(n : ℝ) + 1 - δ| := by
      nlinarith [abs_nonneg (1 + δ), abs_nonneg b, abs_nonneg ((n : ℝ) + 1 - δ), le_abs_self b,
        mul_nonneg (abs_nonneg (1 + δ)) (abs_nonneg b)]
    refine ⟨|b| + |1 + δ| * |b| + |(n : ℝ) + 1 - δ|, fun y hy => ?_⟩
    obtain ⟨startInProof, hV⟩ := hb y hy
    refine ⟨startInProof.trans hbbImpl, fun V => ⟨?_, ?_, fun c a hc => FderivSndContDiffOnSuccIffFderivOfTheory_2.addIdentity_169 hL fderivInProof_19 C δ hφ hy V hc a⟩⟩
    · obtain ⟨hK, hl⟩ := hV V
      have hf : 0 ≤ measurableEqCons y V := (((fderivInProof_19 N 0).2 y hy.1).2 V).2.1
      unfold ConeSpaceToConeEqnData.natDegreeIdentity
      calc |(1 + δ) * distBound_4 (Matrix.of (C.algebraicIndependentIdentity y)) V - ((n : ℝ) + 1 - δ) * measurableEqCons y V + fderivInProof φ y V|
          ≤ |1 + δ| * |distBound_4 (Matrix.of (C.algebraicIndependentIdentity y)) V| + |(n : ℝ) + 1 - δ| * measurableEqCons y V + |fderivInProof φ y V| := by
            have h1 := abs_add_le ((1 + δ) * distBound_4 (Matrix.of (C.algebraicIndependentIdentity y)) V - ((n : ℝ) + 1 - δ) * measurableEqCons y V)
              (fderivInProof φ y V)
            have h2 := abs_sub ((1 + δ) * distBound_4 (Matrix.of (C.algebraicIndependentIdentity y)) V) (((n : ℝ) + 1 - δ) * measurableEqCons y V)
            rw [abs_mul, abs_mul, abs_of_nonneg hf] at h2
            linarith
        _ ≤ |1 + δ| * (b * measurableEqCons y V) + |(n : ℝ) + 1 - δ| * measurableEqCons y V + b * measurableEqCons y V := by
            gcongr
        _ ≤ _ := by
            nlinarith [abs_nonneg (1 + δ), le_abs_self b, mul_nonneg (abs_nonneg (1 + δ)) hf,
              mul_le_mul_of_nonneg_left (le_abs_self b) (mul_nonneg (abs_nonneg (1 + δ)) hf)]
    · have hf : 0 ≤ measurableEqCons y V := (((fderivInProof_19 N 0).2 y hy.1).2 V).2.1
      exact (hV V).2.trans (mul_le_mul_of_nonneg_right hbbImpl hf)
  · have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => logDetIdentity δ φ (X t) (B t)) z := fun z hz =>
      (ContDiffAtProdNormSqTheory_2.contDiffAtEqDeriv_2 hL fderivInProof_19 C δ hφ X B z (hX z hz) (hB z hz)
        (FrequentlyZeroIffEventuallyZeroTheory_2.fieldGt fderivInProof_19 C.toCone hX hB hF hz)).1
    rw [hG.1 _ hu, ConeSpaceToConeEqnData.ballLog]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [(ContDiffAtProdNormSqTheory_2.contDiffAtEqDeriv_2 hL fderivInProof_19 C δ hφ X B z (hX z hz') (hB z hz')
        (FrequentlyZeroIffEventuallyZeroTheory_2.fieldGt fderivInProof_19 C.toCone hX hB hF hz')).2]

end Arithmetic.Hyperbolic
