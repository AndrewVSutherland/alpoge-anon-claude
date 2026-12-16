import Statements.EffectiveRidout
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.RidoutExplicit

theorem EffectiveRidoutProof.definitions_agree :
    @EffectiveRidout.Arithmetic.Roth.coefficientNorm = @_root_.Arithmetic.Roth.coefficientNorm ∧
    @EffectiveRidout.Arithmetic.Roth.logSum = @_root_.Arithmetic.Roth.logSum ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutBound = @_root_.Arithmetic.Roth.RidoutBound ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutWith = @_root_.Arithmetic.Roth.RidoutWith ∧
    @EffectiveRidout.Arithmetic.Roth.ridoutExplicit = @_root_.Arithmetic.Roth.ridoutExplicit :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem EffectiveRidoutProof.statement_eq_proof_type :
    EffectiveRidout.Statement = (type_of% @Arithmetic.Roth.effectiveRidout) :=
  rfl

theorem EffectiveRidoutProof.theoremProved : EffectiveRidout.Statement :=
  @Arithmetic.Roth.effectiveRidout
