import P.BombieriLangHeights.ExplicitTowerBounds.ComputableCurvesFilter
import P.ArithmeticVariants.ExplicitTowerBounds.TowerCondition
import P.ArithmeticVariants.ExplicitTowerBounds.FactorialGt

namespace Arithmetic.TowerFactorials
open AbcStatement Arithmetic.V Arithmetic.V.SharpForm

theorem towerGt_4 :
    NumberFieldGermCondition_3 (fun n β _ => tower 3 (10 ^ 15 * (factorialInProof_31 (GrowthSteps.arithmeticInProof 0)^[9] n β + 1) ^ 5)) fun n β d L =>
      tower 3 (10 ^ 15 * (factorialInProof_31 (GrowthSteps.arithmeticInProof 0)^[9] n β + 1) ^ 5) *
        (d * (1 + Real.log d) ^ tower 3 (10 ^ 15 * (factorialInProof_31 (GrowthSteps.arithmeticInProof 0)^[9] n β + 1) ^ 5) + L) + d := by
  have frames := PointsImpl.towerCondition
  unfold PointsImpl.TowerCondition at frames
  have h := hlengthErr basisAdjoinRange.maximalIdealEqLog hGGIndepHspanHsize.reg hGGIndepHspanHsize.linear hGGIndepHspanHsize.dependent _ _
    (factorialGt_4 boundedParameters.bounded compactnessRegSpecialise.root frames)
  beta_reduce at h
  exact h

theorem goodRegFilter : AbcStatementPairCondition_2 ∧ TowerLogCondition ∧ TowerLogCondition_3 :=
  goodReg compactnessRegSpecialise filterInProof_2 (fun n β => tower 3 (10 ^ 15 * (factorialInProof_31 (GrowthSteps.arithmeticInProof 0)^[9] n β + 1) ^ 5))
    (fun g => by rw [towerFactorial]) towerGt_4

theorem arithmeticInProof_250 : AbcStatementPairCondition_2 := goodRegFilter.1

theorem arithmeticInProof_208 : TowerLogCondition := goodRegFilter.2.1

theorem arithmeticInProof_337 : TowerLogCondition_3 := goodRegFilter.2.2

theorem bombieriLang : SchemeSetting.BombieriLang := schemeSetting_7 arithmeticInProof_337

end Arithmetic.TowerFactorials
