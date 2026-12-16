module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.PairAlgebraicIndependentCondition

@[expose] public section

namespace Arithmetic.V.BoundedDegreeImpl.ExplicitInequalitiesImpl

open AbcStatement NumberField Height Module Arithmetic.V.EffectiveForm

def ValuationConditionENNRealCondition : Prop :=
  ValuationConditionJumpCondition → ∀ G : ℕ → ℕ, ValuationCondition G → ValuationCondition (eNNReal_5 G) ∧ ∀ b, G b ≤ eNNReal_5 G b

def ArithmeticBoundedDegreeCondition : Prop :=
  ∀ G H : ℕ → ℕ, (∀ b, G b ≤ H b) → AbcStatementPairCondition G (atSum G) → AbcStatementPairCondition H (atSum H)

def LangCondition : Prop := LangImpl.LangCondition

def LangCondition_6 : Prop := LangImpl.LangCondition_6

def LangCondition_11 : Prop := LangImpl.LangCondition_11

end Arithmetic.V.BoundedDegreeImpl.ExplicitInequalitiesImpl
