module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsArg
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.JacPar
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrixCondition2
public import P.FixedDegreeWittMethod.CharacteristicPElimination.AvoidsCenters

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.Core


def SubmoduleSubmoduleCondition_6 : Prop := submoduleSubmodule_2 → AlgInfinitePlaceCondition

def PrimeCharPCondition_165 : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], Arithmetic.WittVectorMethod.CharPAuxiliary.CardCondition_3 p K) → AlgInfinitePlaceCondition → ModelHeightCondition

def AbcStatementCondition : Prop := ModelHeightCondition → AbcStatement.SharpInequalityAtCondition

end Arithmetic.WittVectorMethod.Core
