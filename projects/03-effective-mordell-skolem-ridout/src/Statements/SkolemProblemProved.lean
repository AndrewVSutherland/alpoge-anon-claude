import Statements.SkolemProblem
import P.EffectiveHeightBounds.FormHeights.SkolemPeriodAlgebraMap
import P.EffectiveHeightBounds.FormHeights.Tower
import P.EffectiveHeightBounds.FormHeights.SkolemZerosPeriodicExplicit
import P.EffectiveHeightBounds.FormHeights.RangeFactorial
import P.EffectiveHeightBounds.FormHeights.SignsExplicit

set_option smartUnfolding false in
theorem SkolemProblemProof.definitions_agree :
    @SkolemProblem.AbcStatement.tower = @_root_.AbcStatement.tower ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recStep = @_root_.Arithmetic.Roth.Subspace.recStep ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeq = @_root_.Arithmetic.Roth.Subspace.recSeq ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound = @_root_.Arithmetic.Roth.Subspace.SkolemBound ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeqList = @_root_.Arithmetic.Roth.Subspace.recSeqList ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable = @_root_.Arithmetic.Roth.Subspace.SkolemDecidable ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet = @_root_.Arithmetic.Roth.Subspace.SkolemZeroSet ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsLinearRecurrence = @_root_.Arithmetic.Roth.Subspace.IsLinearRecurrence ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceCharPoly = @_root_.Arithmetic.Roth.Subspace.recurrenceCharPoly ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleRecurrence = @_root_.Arithmetic.Roth.Subspace.IsSimpleRecurrence ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.torsionBound = @_root_.Arithmetic.Roth.Subspace.torsionBound ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.ZerosPeriodicFrom = @_root_.Arithmetic.Roth.Subspace.ZerosPeriodicFrom ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod = @_root_.Arithmetic.Roth.Subspace.skolemPeriod ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic = @_root_.Arithmetic.Roth.Subspace.SkolemZerosPeriodic ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit = @_root_.Arithmetic.Roth.Subspace.skolemExplicit ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith = @_root_.Arithmetic.Roth.Subspace.PositivityThresholdWith ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith = @_root_.Arithmetic.Roth.Subspace.PositivityFiniteWith ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep = @_root_.Arithmetic.Roth.Subspace.recurrenceStep ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence = @_root_.Arithmetic.Roth.Subspace.listRecurrence ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleList = @_root_.Arithmetic.Roth.Subspace.IsSimpleList ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit = @_root_.Arithmetic.Roth.Subspace.signsExplicit :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SkolemProblemProof.statement_eq_proof_type :
    SkolemProblem.Statement = ((type_of% @Arithmetic.Roth.Subspace.skolemDecidable) ∧
      (type_of% @Arithmetic.Roth.Subspace.skolemZeroSet) ∧
      (type_of% @Arithmetic.Roth.Subspace.skolemBound_explicit) ∧
      (type_of% @Arithmetic.Roth.Subspace.computable_skolemExplicit) ∧
      (type_of% @Arithmetic.Roth.Subspace.positivityDecision) ∧
      (type_of% @Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit) ∧
      (type_of% @Arithmetic.Roth.Subspace.positivity_explicit)) :=
  rfl

theorem SkolemProblemProof.theoremProved : SkolemProblem.Statement :=
  ⟨@Arithmetic.Roth.Subspace.skolemDecidable,
    @Arithmetic.Roth.Subspace.skolemZeroSet,
    @Arithmetic.Roth.Subspace.skolemBound_explicit,
    @Arithmetic.Roth.Subspace.computable_skolemExplicit,
    @Arithmetic.Roth.Subspace.positivityDecision,
    @Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit,
    @Arithmetic.Roth.Subspace.positivity_explicit⟩
