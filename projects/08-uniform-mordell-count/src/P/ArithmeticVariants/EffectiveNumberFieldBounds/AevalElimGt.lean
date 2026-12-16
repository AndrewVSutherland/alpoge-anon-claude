module
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.InjectiveAlgebraMap
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.NotExceptionalElim
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.AevalElim
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.Hnext
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

namespace Corollaries.ModelValuationSubringFieldAdjoinData
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

theorem aevalElimGt {G G' : ℕ → ℕ} (h : ClosedConditionDimCondition 1 G G') :
    ((MvPolynomialCardCondition_4 G fun g d => G (g + d)) → CorollariesCondition_4 G') ∧ (MvPolynomialCardCondition_7 G G → CorollariesCondition_5 G') :=
  bGtHnext iterateSuccPos injectiveAlgebraMap_11 notExceptionalElim aevalElim_9 G G' h

end Corollaries.ModelValuationSubringFieldAdjoinData
