import P.NumberFieldHouses.RestrictionOfScalars.TowerGt
import P.NumberFieldHouses.IntegralPointsAllDegrees.Range
import P.NumberFieldHouses.PlaneModels.ExplicitConstantsForm
import P.EffectiveVojtaInequality.FunctionFieldDerivations.FieldBaseChangeCompatibility
import P.NumberFieldHouses.IntegralPointsAllDegrees.ComputableRange
import P.NumberFieldHouses.CandidateOrderBounds.ComputableComputableFactorial
import P.EffectiveVojtaInequality.FunctionFieldDerivations.AckBounded

namespace Arithmetic.AllDegreesForm.BoundedDegree
open KeepKeepData NumberField E.LamIdentityAbcStatementCondition
open AbcStatement (tower)

def rangeInProof_91 (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (4 * k + 160)
def rangeInProof_88 : ℕ → ℕ → ℕ := allDegreesFormRange rangeInProof_91
def rangeInProof_89 : ℕ → ℕ := rangeInProof_9 rangeInProof_88

open BinaryForms.ComputableRangeCondition in
theorem computableGtRange_18 : (Computable fun q : ℕ × ℕ => rangeInProof_88 q.1 q.2) ∧ Computable rangeInProof_89 :=
  have h : Computable rangeInProof_91 := computableGt_7 (.const 2) (computableGt_7 (.const 2) (computableGt_7 (.const 2)
    (computableGt_6 (computableGt_5 (.const 4) computableGtA) (.const 160))))
  ⟨computableGt_39 h, computableRange_2 h⟩

variable (slope : NumberFieldOrderReductionCondition)
include slope

theorem rangeInProof_72 : HouseConditionCondition rangeInProof_91 := by
  intro F _ _ ι κ _ _ n s k J hι hκ hn hnk hs hJImpl
  have one : k ≤ 2 ^ (k + 20) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have factorialBound : 36 * (k + 20) + 460 ≤ 2 ^ (4 * k + 160) := by
    have := Nat.lt_two_pow_self (n := 4 * k)
    rw [pow_add]
    omega
  have factor : towerConstantsMax_2 n k k ≤ rangeInProof_91 k := SubIffFamCondition_2.belowInProof_4
    (belowInProof_17 (by omega) hn (hnk.trans one) one (SubIffFamCondition_2.belowInProof_7 one (by omega))) factorialBound
  have exponent : maxConstantFamily n ≤ rangeInProof_91 k :=
    SubIffFamCondition_2.belowInProof_7 (y := 2 ^ (4 * k + 160)) (powBoundInProof_146 hn (hnk.trans one)) (by omega)
  refine UniformVojtaSteps.ExplicitInequalitiesImpl.ValuationConditionBaseBoundCondition.mulLeMulOfNonnegRightCastLe_2 (leSelfPowTwoNeZeroGt slope hn hnk F ι κ s k J hι hκ hs le_rfl ?_) factor
  exact (((logBound_18 _ F).2.1 _ _ factor).trans ((valueNonnegUnfold_2 F).2.2.2.1 _ _ exponent)).trans hJImpl

theorem rangeInProof_79 : ArithmeticAllDegreesFormCondition_66 rangeInProof_88 :=
  modelSubmoduleMono (rangeInProof_72 slope)

open PlaneModel in
theorem rangeInProof_87 : NumberFieldPlaneModelCondition rangeInProof_89 :=
  rangeInProof_85 (rangeInProof_72 slope) hoverSubmodule
    (unfoldHderivLift valuationSubringAlgebraicNumbers abelianSetting_2 (hRPolynomial abelianSetting_2) hoverSubmodule aevalDistinct_3) valueAlgebraMap
    polynomialMvPolynomial_5 finiteDimensionalAlgebraicNumbers

theorem explicitInequalitiesGtAck : UniformVojtaSteps.ExplicitInequalitiesImpl.ArithmeticAllDegreesFormCondition_8 fun g => ack 12 (g + 5) :=
  (Variants.BelowCondition.rootIff_6 (rangeInProof_72 slope)).mono (explicitInequalitiesLeAck fun j => by
    have h : 4 * j + 160 ≤ 2 ^ (j + 180) := by
      have := Nat.lt_two_pow_self (n := j)
      rw [pow_add]
      omega
    exact monotoneTower 3 (h.trans (Nat.pow_le_pow_right two_pos (yLeTower 4 _))))

theorem variantsBelowCondition : AbcStatementPairCondition_4 := (Variants.BelowCondition.pointsExplicitInequalities (rangeInProof_72 slope)).1

end Arithmetic.AllDegreesForm.BoundedDegree
