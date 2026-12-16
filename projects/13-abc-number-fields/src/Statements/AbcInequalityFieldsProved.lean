import Statements.AbcInequalityFields
import P.NumberFieldAbc.NumberFieldGaussianGeometry.LinLtOrGe
import P.NumberFieldAbc.FixedDegreeInequality.AbcInequalityRelativeRelativeForm
import P.NumberFieldAbc.RelativeForm.ArithmeticRelativeForm
import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAllDegreesOfRelativeAt

set_option smartUnfolding false in
theorem PublishedStatementProof.definitions_agree :
    @AbcInequalityFields.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht ∧
    @AbcInequalityFields.AbcStatement.logarithmicRadical = @_root_.AbcStatement.logarithmicRadical ∧
    @AbcInequalityFields.AbcStatement.tower = @_root_.AbcStatement.tower ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAt = @_root_.AbcStatement.SharpInequalityAt ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees = @_root_.AbcStatement.SharpInequalityAllDegrees ∧
    @AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree = @_root_.Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧
    @AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree = @_root_.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PublishedStatementProof.statement_eq_proof_type :
    AbcInequalityFields.Statement = ((type_of% (Arithmetic.RelativeForm.sharpInequalityAllDegrees_of_relativeAt Arithmetic.RelativeForm.relativeAt_tower)) ∧
      (type_of% Arithmetic.FixedDegree.sharpInequalityFixedDegree) ∧
      (type_of% Arithmetic.AllDegreesForm.BoundedDegree.inequalityFixedDegree)) :=
  rfl

theorem PublishedStatementProof.theoremProved : AbcInequalityFields.Statement :=
  ⟨(Arithmetic.RelativeForm.sharpInequalityAllDegrees_of_relativeAt Arithmetic.RelativeForm.relativeAt_tower),
    Arithmetic.FixedDegree.sharpInequalityFixedDegree,
    Arithmetic.AllDegreesForm.BoundedDegree.inequalityFixedDegree⟩
