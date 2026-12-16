import P.VojtaSharpForm.GermDepthBounds.JumpGtAck
import P.DiophantineApplications.CurveFunctionFields.BasisDerivation
import P.DiophantineApplications.CurveFunctionFields.CorollariesCurves
import P.DiophantineApplications.CurveDerivativeSizes.IsAlgebraicZeroHcomapEq
import P.DiophantineApplications.CurveFunctionFields.HspanLinearMap
import P.DiophantineApplications.CurveDerivativeSizes.Integral
import P.DiophantineApplications.CrossRatioHeights.HGFinrank
import P.DiophantineApplications.RationalDistanceSets.EncardENat2
import P.EffectiveFunctionFields.IntegralPointCorollaries.ExistsComputable
import P.ArithmeticVariants.EffectiveNumberFieldBounds.AevalElimGt
import P.VojtaSharpForm.GermDepthBounds.AdjoinRange

namespace Arithmetic.CurveAndDistanceBounds
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Corollaries Corollaries.Curves Corollaries.ModelValuationSubringFieldAdjoinData

structure GeneratorsCondition (A B C : ℕ → ℕ) : Prop where
  integralInProof_23 : Integral.NumberFieldIntegralPointsBound A
  degree : NumberFieldGenusCondition_2 B
  finsuppEqAdd : NumberFieldGenusCondition B
  integralInProof_7 : Integral.NumberFieldEncardCondition_2 C
  line : IsSquareCosphericalTheory.RationalDistanceNearLineOrCircle (C 0)
  general : IsSquareCosphericalTheory.RationalDistanceGeneralPosition (C 0)
  line_or_circle : RationalDistanceSets.RationalDistanceLineOrCircle (C 0)

theorem generatorsCondition_3 {G A B C : ℕ → ℕ} (h : ValuationCondition G) (frames : MvPolynomialCardCondition_7 G G) (hA : ClosedConditionDimCondition 1 (jump^[1] G) A)
    (hB : ClosedConditionDimCondition 5 (jump^[1] G) B) (hC : ClosedConditionDimCondition (0 + 1) (jump^[6] G) C) : GeneratorsCondition A B C := by
  have integral : Integral.CorollariesIntegralCondition := Integral.factsSmooth hGFinrank
    (isAlgebraicZeroHcomapEq corollariesCurves hspanLinearMap) (linearMapToSpanSingleton hspanLinearMap) hspanLinearMap
  have up : ∀ i k n, k + i ≤ n → ClosedConditionDimCondition k (jump^[i] G) (jump^[n] G) := fun i k n hn => ⟨h.valuationConditionEffectiveForm i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.jumpLeRoot (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → CorollariesCondition_5 (jump^[n] G) := fun n hn =>
    (aevalElimGt (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (Curves.integralInProof_6 _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have c := (Curves.integralInProof_6 _ _ hB).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have d := RationalDistanceSets.integralInProof_19 _ _ hC f₆ c₆.1 c₆.2
  exact ⟨(integral _ _ hA).2.1 (first 1 le_rfl), c.1, c.2, (integral _ _ hC).2.2 c₆.2, d.1, d.2,
    RationalDistanceSets.encardENat_2 hC.lift f₆ c₆.1 c₆.2⟩

theorem cardEqGenus : GeneratorsCondition (fun g => ack 7 (g + 5)) (fun g => ack 11 (g + 5)) fun g => ack 12 (g + 5) :=
  generatorsCondition_3 valuationConditionTower V.SharpForm.towerCondition.1 (jumpGtAck valuationConditionTower towerLeAck_2 1 1 rfl)
    (jumpGtAck valuationConditionTower towerLeAck_2 5 1 rfl) (jumpGtAck valuationConditionTower towerLeAck_2 (0 + 1) 6 rfl)

theorem ackGt_7 : NumberFieldGenusCondition_2 fun g => ack 11 (g + 5) := cardEqGenus.degree

theorem ackGt_24 : NumberFieldGenusCondition fun g => ack 11 (g + 5) := cardEqGenus.finsuppEqAdd

theorem nfIntegralPoints_card_le : Integral.NumberFieldIntegralPointsBound fun g => ack 7 (g + 5) := cardEqGenus.integralInProof_23

theorem integralGtAck_2 : Integral.NumberFieldEncardCondition_2 fun g => ack 12 (g + 5) := cardEqGenus.integralInProof_7

theorem rationalDistance_nearLineOrCircle : IsSquareCosphericalTheory.RationalDistanceNearLineOrCircle (ack 12 5) := by
  have h := cardEqGenus.line
  beta_reduce at h
  rwa [Nat.zero_add] at h

theorem rationalDistance_generalPosition : IsSquareCosphericalTheory.RationalDistanceGeneralPosition (ack 12 5) := by
  have h := cardEqGenus.general
  beta_reduce at h
  rwa [Nat.zero_add] at h

theorem rationalDistance_lineOrCircle : RationalDistanceSets.RationalDistanceLineOrCircle (ack 12 5) := by
  have h := cardEqGenus.line_or_circle
  beta_reduce at h
  rwa [Nat.zero_add] at h

end Arithmetic.CurveAndDistanceBounds
