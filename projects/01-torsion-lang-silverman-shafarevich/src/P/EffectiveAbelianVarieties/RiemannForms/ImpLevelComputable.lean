import P.EffectiveAbelianVarieties.RiemannForms.MulIdentityPeriodComplex
import P.EffectiveAbelianVarieties.RiemannForms.ComputableFunProp
import P.EffectiveAbelianVarieties.RiemannForms.AlgebraMapAlgebraicNumbers
import P.EffectiveAbelianVarieties.RiemannForms.Factorial3
import P.EffectiveAbelianVarieties.RiemannForms.MatrixZModCarrier
import P.EffectiveAbelianVarieties.RiemannForms.FunPropGood
import P.EffectiveAbelianVarieties.RiemannForms.TorsionCondition
import P.EffectiveAbelianVarieties.RiemannForms.ComputableFactorial
import P.EffectiveAbelianVarieties.RiemannForms.Isomorphic2
import P.EffectiveAbelianVarieties.RiemannForms.Factorial6
import P.EffectiveAbelianVarieties.RiemannForms.MatrixRingAut
import P.EffectiveAbelianVarieties.RiemannForms.ComputableCondition

namespace ExplicitAbelianVarieties

variable {β : ℕ → ℕ}

theorem ComputableMatrixCondition_2.linearUnit_2 (h : ComputableMatrixCondition_2 β) (hβ : Computable β) : ComputableComplexCondition_2 β :=
  funPropGood_3 hβ linearUnit mulIdentityPeriodComplex (computableFunProp hβ h) (funPropDual matrixRingAut)

theorem ComputableMatrixCondition_2.factorialInProof_45 (h : ComputableMatrixCondition_2 β) (hβ : Computable β) : ComputableFactorialCondition_3 β :=
  computableFactorial_29 hβ addSubgroupMatrix numberFieldMatrix h

theorem ComputableMatrixCondition_2.linearUnitLowLevel (h : ComputableMatrixCondition_2 β) (hβ : Computable β) : ComputableMatrixConditionCondition β :=
  subalgebraMatrixComputable_3 hβ algebraMapAlgebraicNumbers linearUnit (h.linearUnit_2 hβ) (lowLevel hβ (h.factorialInProof_45 hβ))
    sMembership_13

theorem levelBGt (h : IsWeightedHomogeneousLogHeightTheory.valuationInProof ∨ Arithmetic.AbelianHeights.MatrixSiegelCondition_4) : ComputableMatrixConditionCondition_3 :=
  have ⟨_, _, h, level⟩ := factorialDivisibility h
  funPropGood fun b => (bGt_2 h level b).linearUnitLowLevel (.const b)

theorem impLevelComputable (h : IsWeightedHomogeneousLogHeightTheory.ComputableCondition) : ComputableMatrixConditionCondition_2 :=
  impInProof_9 ((levelComputable h).linearUnitLowLevel .id)

end ExplicitAbelianVarieties
