import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2
import P.EffectiveLogDerivatives.IteratedJumpBounds.HconstJumpBaseHG
import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound
import P.EffectiveVojtaInequality.ModelProximityRelations.ComputableConst
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

namespace Arithmetic.TangentVectorBounds

open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.Variants.LogDerivativeLemmas

theorem constGt_5 (s : BirationalData) : ChainLiftValidData const fun H =>
    NumberFieldCardCondition_19 H ∧ NumberFieldCardCondition_17 H ∧ MvPolynomialCardCondition_37 H ∧ MvPolynomialCardCondition_32 H :=
  jumpGt s WronskianSimpleTheory.locInProof_2 WronskianSimpleTheory.monoHGHsize WronskianSimpleTheory.levelAdjoin HGIterateSuccApplyTheory.hconstJumpBaseHG.1 HGIterateSuccApplyTheory.hconstJumpBaseHG.2.2

theorem explicitInequalities_5 (s : BirationalData) : ExplicitInequalitiesImpl :=
  explicitInequalities s WronskianSimpleTheory.locInProof_2 WronskianSimpleTheory.monoHGHsize WronskianSimpleTheory.levelAdjoin computableConst HGIterateSuccApplyTheory.hconstJumpBaseHG

end Arithmetic.TangentVectorBounds
