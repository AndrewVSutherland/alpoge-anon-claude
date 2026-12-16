import P.EffectiveFaltingsCosets.IntegralSpecialisations.ArithmeticEffectiveForm
import P.EffectiveFaltingsCosets.GenericPointSpecialisation.PointZeroMem
import P.EffectiveFaltingsCosets.GenericPointSpecialisation.HcHomogeneous
import P.EffectiveFaltingsCosets.AdditionLawLogForms.HgenMvPolynomial
import P.EffectiveVojtaInequality.SizedFunctionFields.ArithmeticEffectiveForm
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AlgebraicClosureIntermediateField
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.LiftCondition
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.HcardHclos
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LeTransLeSelfPow
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.FinsetSumDerivationApply
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ValuationConditionPowBound
import P.EffectiveFaltingsCosets.AdditionLawLogForms.ValuationConditionIsAlgebraic
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ResultantIffRoots
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.FieldEqRange
import P.EffectiveFunctionFields.DivisorialForms.LamHstat
import P.EffectiveFaltingsCosets.EffectiveCosetList.GG
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.IdealMvPolynomial

namespace Arithmetic.AckermannBounds.LogCotangentImpl

open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent

theorem valuationConditionEffectiveForm (i j : ℕ) (h : i < j := by norm_num) :
    ClosedConditionDimCondition 1 (Arithmetic.V.EffectiveForm.jump^[i] vojtaConst) (Arithmetic.V.EffectiveForm.jump^[j] vojtaConst) :=
  arithmeticEffectiveForm_33 h

theorem vojtaConstArithmetic_2 (j : ℕ) (h : 0 < j := by norm_num) : ClosedConditionDimCondition 1 vojtaConst (Arithmetic.V.EffectiveForm.jump^[j] vojtaConst) := by
  have := valuationConditionEffectiveForm 0 j h
  rwa [Function.iterate_zero_apply] at this

theorem hGGIndepHspanHsize (i : ℕ) (h : 0 < i := by norm_num) : BallEtaleSizedIteratesData (Arithmetic.V.EffectiveForm.jump^[i] vojtaConst) :=
  arithmeticEffectiveForm_31 _ fun b => by
    have := (vojtaConstArithmetic_2 i h).2 b
    rwa [Function.iterate_one] at this

theorem arithmeticEffectiveForm_5 (j : ℕ) (h : 3 < j) : PointSupportMatrixCondition (Arithmetic.V.EffectiveForm.jump^[j] vojtaConst) :=
  have normLePow := hcardHclos _ _ (valuationConditionEffectiveForm 1 2)
  gCondition_10 hgenMvPolynomial mvPolynomialInProof_306 _ _ (valuationConditionEffectiveForm 3 j h) (hGGIndepHspanHsize 3) (liftCondition_14 _ _ (valuationConditionEffectiveForm 1 3) (hGGIndepHspanHsize 1))
    (valuationConditionPowBound hcHomogeneous hgenMvPolynomial _ _ (valuationConditionEffectiveForm 2 3) (hGGIndepHspanHsize 2) normLePow)
    (valuationConditionIsAlgebraic _ _ (valuationConditionEffectiveForm 2 3) (hGGIndepHspanHsize 2) normLePow) (hsizeHaveI _ _ (valuationConditionEffectiveForm 2 3) (hGGIndepHspanHsize 2) normLePow)

theorem cosetListWith_vojtaConst :
    CosetListWith (Arithmetic.V.EffectiveForm.jump^[6] vojtaConst) (atSum (Arithmetic.V.EffectiveForm.jump^[6] vojtaConst)) :=
  gHJ_2 _ _ _ (valuationConditionEffectiveForm 4 5) (valuationConditionEffectiveForm 5 6) (hGGIndepHspanHsize 4) (hcardValuationCondition _ _ (valuationConditionEffectiveForm 4 5) (hGGIndepHspanHsize 4))
    (leTransLeSelfPow pointZeroMem _ _ (valuationConditionEffectiveForm 1 4).1 (hcardValuationCondition _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1)))
    (valuationConditionLift (haveICharZero charZeroCharZeroOfInjectiveAlgebra) _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1))
    (valuationConditionPowBound hcHomogeneous hgenMvPolynomial _ _ (valuationConditionEffectiveForm 2 4) (hGGIndepHspanHsize 2) (hcardHclos _ _ (valuationConditionEffectiveForm 1 2)))
    (arithmeticEffectiveForm_5 4 (by norm_num)) (univFilter_26 _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1)) (lamHstat _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1))

theorem computable_jump_iterate_vojtaConst (i : ℕ) : Computable (Arithmetic.V.EffectiveForm.jump^[i] vojtaConst) ∧
    Computable₂ (atSum (Arithmetic.V.EffectiveForm.jump^[i] vojtaConst)) :=
  open Corollaries.GeneratedCotangent in
  ⟨computableArithmetic_2 computableConst Arithmetic.VojtaEffective.computableVojtaConst.1 i,
    computableArithmetic_3 (computableArithmetic_2 computableConst Arithmetic.VojtaEffective.computableVojtaConst.1 i)⟩

end Arithmetic.AckermannBounds.LogCotangentImpl
