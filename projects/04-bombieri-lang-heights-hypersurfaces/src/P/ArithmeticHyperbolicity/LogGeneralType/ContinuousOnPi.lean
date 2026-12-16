import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.LogGeneralType.AnalyticAtClosedBall
import P.ArithmeticHyperbolicity.LogGeneralType.ContDiffAtEqDeriv
import P.ArithmeticHyperbolicity.LogGeneralType.PtsLeEval
import P.ArithmeticHyperbolicity.LogGeneralType.ExistsIsRelPrimePderiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log

private lemma mulLeMulOfNonnegRightLeAbsSelf_2 {a κ q f l b : ℝ} (hf : 0 ≤ f) (hq : |q| ≤ b * f) (hl : |l| ≤ b * f) :
    |a * q - κ * f + l| ≤ (|b| + |a| * |b| + |κ|) * f := by
  have hb : b * f ≤ |b| * f := mul_le_mul_of_nonneg_right (le_abs_self b) hf
  have h1 : |a * q| ≤ |a| * (|b| * f) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq.trans hb) (abs_nonneg a)
  have h2 : |κ * f| = |κ| * f := by rw [abs_mul, abs_of_nonneg hf]
  calc |a * q - κ * f + l| ≤ |a * q| + |κ * f| + |l| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ |a| * (|b| * f) + |κ| * f + |b| * f := by rw [h2]; linarith
    _ = _ := by ring

theorem continuousOnPi : ArithmeticHyperbolicCondition_2 := by
  intro hL hG fderivInProof_19 hclosedInProof_3 N n C δ φ hφ
  refine ⟨⟨fun y => IsSelfAdjointImStarDotProductMulTheory.existsIsRelPrimePderiv fun V => C.natDegreeIdentity δ φ y V, ?_, fun y hy => ?_⟩, ?_, fun X c z hX hc hB =>
    ContDiffAtProdNormSqTheory.contDiffAtEqDeriv_2 hL fderivInProof_19 C δ hφ X c z hX hc hB, fun X c hX hc hB => ?_⟩
  · refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    have h := fun V => IsSelfAdjointImStarDotProductMulTheory.continuousOnGtDeriv C δ hφ V
    unfold IsSelfAdjointImStarDotProductMulTheory.existsIsRelPrimePderiv
    fun_prop (disch := assumption)
  · obtain ⟨A, hA, hform⟩ := IsSelfAdjointImStarDotProductMulTheory.isHermitianEqDistBound hL fderivInProof_19 C δ hφ hy
    have hq : Matrix.of (IsSelfAdjointImStarDotProductMulTheory.existsIsRelPrimePderiv fun V => C.natDegreeIdentity δ φ y V) = A := by
      rw [← IsSelfAdjointImStarDotProductMulTheory.matrixEqA hA]; congr 2; funext V; exact hform V
    refine ⟨?_, fun V => ?_⟩
    · show (Matrix.of (IsSelfAdjointImStarDotProductMulTheory.existsIsRelPrimePderiv fun V => C.natDegreeIdentity δ φ y V)).IsHermitian
      rw [hq]; exact hA
    · show C.natDegreeIdentity δ φ y V = distBound_4 (Matrix.of (IsSelfAdjointImStarDotProductMulTheory.existsIsRelPrimePderiv fun V => C.natDegreeIdentity δ φ y V)) V
      rw [hq, hform]
  · obtain ⟨b, hb⟩ := FderivSndContDiffOnSuccIffFderivOfTheory.ptsLeEval hL fderivInProof_19 hclosedInProof_3 C hφ
    set κ : ℝ := ((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ
    have hbbImpl : b ≤ |b| + |1 + δ| * |b| + |κ| := by
      nlinarith [abs_nonneg (1 + δ), abs_nonneg b, abs_nonneg κ, le_abs_self b,
        mul_nonneg (abs_nonneg (1 + δ)) (abs_nonneg b)]
    refine ⟨|b| + |1 + δ| * |b| + |κ|, fun y hy => ?_⟩
    obtain ⟨startInProof, hV⟩ := hb y hy
    refine ⟨startInProof.trans hbbImpl, fun V => ⟨?_, ?_, fun c a hc => FderivSndContDiffOnSuccIffFderivOfTheory.addIdentity_169 hL fderivInProof_19 C δ hφ hy V hc a⟩⟩
    · have hf : 0 ≤ measurableEqCons y V := (((fderivInProof_19 N 0).2 y hy.1).2 V).2.1
      exact mulLeMulOfNonnegRightLeAbsSelf_2 hf (hV V).1 (hV V).2
    · have hf : 0 ≤ measurableEqCons y V := (((fderivInProof_19 N 0).2 y hy.1).2 V).2.1
      exact (hV V).2.trans (mul_le_mul_of_nonneg_right hbbImpl hf)
  · have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => C.logDetIdentity δ φ (X t) (c t)) z := fun z hz =>
      (ContDiffAtProdNormSqTheory.contDiffAtEqDeriv_2 hL fderivInProof_19 C δ hφ X c z (hX z hz) (hc z hz)
        (FrequentlyZeroIffEventuallyZeroTheory.analyticAtClosedBall fderivInProof_19 C.toPair hX hc hB hz)).1
    rw [hG.1 _ hu, ConeSpaceToConeEqnData.ballLog]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [(ContDiffAtProdNormSqTheory.contDiffAtEqDeriv_2 hL fderivInProof_19 C δ hφ X c z (hX z hz') (hc z hz')
        (FrequentlyZeroIffEventuallyZeroTheory.analyticAtClosedBall fderivInProof_19 C.toPair hX hc hB hz')).2]

end Arithmetic.Hyperbolic.Log
