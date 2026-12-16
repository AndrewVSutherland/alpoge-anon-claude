module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
public import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition3

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.BoundedDegreeImpl.ExplicitInequalitiesImpl LangCondition_9

theorem hGWeak (all : JumpConditionCondition) (lang : LangCondition_15) : JumpConditionLangCondition := by
  intro A hA G' hG'
  have weak : ExistsLiftAllPowGtLangData (jump^[8] A) := hA.2.1 _ fun b => by simpa using hA.1.jumpLeRoot 0 8 b
  have sections : LangImpl.PairAlgebraicIndependentCondition_2 (jump^[9] A) :=
    langCondition _ _ (liftJump hA.1 8 fun _ => le_rfl) weak.existsLift.1 weak.existsLift.2.2.2.2.2.2.2.1
      weak.encardInProof
  have impArithmeticGt : PairMvPolynomialCondition (jump^[9] A) (jump^[9] A) := (all A hA _ fun _ => le_rfl).2.2
  exact lang _ _ (liftJump hA.1 9 hG') sections impArithmeticGt

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
