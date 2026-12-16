module
public import P.EffectiveLogDerivatives.AckermannBounds.ValuationConditionCardCondition

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds Arithmetic.V.EffectiveLogDerivatives

def ModelConditionCondition_7 : Prop := ValuationConditionCardCondition 3 SizeCalculus.ModelCondition

def ArithmeticVariantsCondition_40 : Prop := ValuationConditionCardCondition 3 ModelIdealCondition_2

def ArithmeticVariantsCondition_55 : Prop := ValuationConditionCardCondition 4 SectionsConesFramesSeparatesData

def ArithmeticVariantsCondition_13 : Prop := ValuationConditionCardCondition 7 ArithmeticAllDegreesFormCondition_8

def ArithmeticVariantsCondition_51 : Prop := ValuationConditionCardCondition 8 MvPolynomialCardCondition_26

def ArithmeticVariantsCondition_43 : Prop := ValuationConditionCardCondition 8 PairCardCondition

def ArithmeticVariantsCondition_54 : Prop := ValuationConditionCardCondition 8 fun G => ModelProximityRelations.IdealMvPolynomialCondition_22 G fun _ => True

def ArithmeticVariantsCondition_34 : Prop := ValuationConditionCardCondition 8 NumberFieldCardCondition_2

def ArithmeticVariantsCondition_45 : Prop := ValuationConditionCardCondition 8 Field.CharZeroMvPolynomialCondition_17

def ArithmeticVariantsCondition_48 : Prop := ValuationConditionCardCondition 8 MvPolynomialCardCondition_12

def ArithmeticVariantsCondition_39 : Prop := ValuationConditionCardCondition 8 MvPolynomialCardCondition_20

def ArithmeticVariantsCondition_37 : Prop := ValuationConditionCardCondition 8 SystemLeadCondition_4

def ArithmeticVariantsCondition_53 : Prop := ValuationConditionCardCondition 8 SystemLeadCondition

def LangCondition_19 : Prop := ValuationConditionCardCondition 8 LangImpl.NumberFieldPolynomialCondition

def LangCondition_9 : Prop := ValuationConditionCardCondition 8 fun G => LangImpl.PairAlgebraicIndependentCondition_4 G (atSum G)

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
