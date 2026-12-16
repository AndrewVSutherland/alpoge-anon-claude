import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.PointedCurveNormalForms.AddMembership
import P.PointedCurveHeights.SmoothPlaneCurves.MvPolynomialMemAdjoin
import P.PointedCurveHeights.SmoothPlaneCurves.SmoothLocalization
import P.PointedCurveHeights.PointedCurveNormalForms.MvPolynomialEqTop

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves
open GenusImpl GenusImpl.NormalForms CoeffNsmulSingleZeroMulEqSmulTheory StepProofs.IsDomainIsIntegrallyClosedCondition_2

theorem hdiscCoprime : ArithmeticCondition_574 := by
  intro hC R _ _ _ g D hg hs hD hdisc
  have hcop : (4 * g + 1).Coprime (4 * g) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hrel : ∀ (t : Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) (u : Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)),
      ∃ F, MvPolynomialAevalCondition_4 (4 * g + 1) (4 * g) (arithmeticGenus_2 D t) (addMembership_3 D u) F := fun t u =>
    (hC.rootIff.relation R (4 * g + 1) (4 * g) _ _ (by omega) (by omega) hcop (coeffCondition_18 hD t)
      (coeffConditionAddMembership hD u)).2.2.2 g D inferInstance hD (addMemFMembershipMem t) (addMembershipMembership u)
  choose F hF using hrel
  have hspanImpl := LiftTmulBaseChangeTheory.mvPolynomialEqTop hC hD hg hs hdisc F hF
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.ofLocalizationSpanTarget _ _ hspanImpl ?_
  rintro ⟨_, ⟨l, rfl⟩⟩
  have hsmImpl := EtaleChart.smoothLocalization_2 hC.rootIff (by omega) (by omega) hcop (addMemFMembershipMem l.1) (addMembershipMembership l.2)
    (coeffCondition_18 hD l.1) (coeffConditionAddMembership hD l.2) (hF l.1 l.2) fun x hx =>
      Mk'EqIffEqMulExistsDerivativeMulEqTheory.mvPolynomialMemAdjoin_2 hC.rootIff hD (by omega) (by omega) hcop (addMemFMembershipMem l.1) (addMembershipMembership l.2)
        (coeffCondition_18 hD l.1) (coeffConditionAddMembership hD l.2) (hF l.1 l.2) hx
  rw [← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
  exact hsmImpl

end Arithmetic.MilnorWood.PlaneCurves
