import Statements.AbcInequalityRationals
import P.AbcPolynomialMethod.AbcOverRationals.RationalAbcTheorem

set_option smartUnfolding false in
theorem AbcInequalityRationalsProof.definitions_agree :
    @AbcInequalityRationals.AbcStatement.naturalRadical = @_root_.AbcStatement.naturalRadical ∧
    @AbcInequalityRationals.AbcStatement.NaturalInequalityAt = @_root_.AbcStatement.NaturalInequalityAt ∧
    @AbcInequalityRationals.AbcStatement.tower = @_root_.AbcStatement.tower ∧
    @AbcInequalityRationals.AbcStatement.AbcInequality = @_root_.AbcStatement.AbcInequality :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem AbcInequalityRationalsProof.statement_eq_proof_type :
    AbcInequalityRationals.Statement = (type_of% Arithmetic.abcInequalityRationals) :=
  rfl

theorem AbcInequalityRationalsProof.theoremProved : AbcInequalityRationals.Statement :=
  Arithmetic.abcInequalityRationals
