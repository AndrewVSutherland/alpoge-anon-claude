import Statements.EffectiveSubspace
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.EffectiveSubspace

theorem EffectiveSubspaceProof.definitions_agree :
    @EffectiveSubspace.Arithmetic.Roth.Subspace.infiniteNorm = @_root_.Arithmetic.Roth.Subspace.infiniteNorm ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.finiteNorm = @_root_.Arithmetic.Roth.Subspace.finiteNorm ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.relativeLogHeight = @_root_.Arithmetic.Roth.Subspace.relativeLogHeight ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.affineHeight = @_root_.Arithmetic.Roth.Subspace.affineHeight ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.formHeight = @_root_.Arithmetic.Roth.Subspace.formHeight ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.listHeight = @_root_.Arithmetic.Roth.Subspace.listHeight ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.leftHandSide = @_root_.Arithmetic.Roth.Subspace.lhs ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.Frames = @_root_.Arithmetic.Roth.Subspace.Frames ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound = @_root_.Arithmetic.Roth.Subspace.singleBound :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EffectiveSubspaceProof.statement_eq_proof_type :
    EffectiveSubspace.Statement = (type_of% @ExplicitBounds.SubspaceTheorem.effectiveSubspace) :=
  rfl

theorem EffectiveSubspaceProof.theoremProved : EffectiveSubspace.Statement :=
  @ExplicitBounds.SubspaceTheorem.effectiveSubspace
