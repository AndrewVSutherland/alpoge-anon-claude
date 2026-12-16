import Statements.SkolemPositivity
import P.EffectiveHeightBounds.SkolemAndPositivity.ComputableIffFilter
import P.EffectiveHeightBounds.FormHeights.RangeFactorial

theorem SkolemPositivityProof.definitions_agree :
    @SkolemPositivity.Arithmetic.Roth.Subspace.IsLinearRecurrence = @_root_.Arithmetic.Roth.Subspace.IsLinearRecurrence ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly = @_root_.Arithmetic.Roth.Subspace.recurrenceCharPoly ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.torsionBound = @_root_.Arithmetic.Roth.Subspace.torsionBound ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.expPolySum = @_root_.Arithmetic.Roth.Subspace.expPolySum ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod = @_root_.Arithmetic.Roth.Subspace.skolemPeriod ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceStep = @_root_.Arithmetic.Roth.Subspace.recurrenceStep ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.listRecurrence = @_root_.Arithmetic.Roth.Subspace.listRecurrence ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.IsSimpleList = @_root_.Arithmetic.Roth.Subspace.IsSimpleList ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsRecurrence = @_root_.Arithmetic.Roth.Positivity.IsRecurrence ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsClassForm = @_root_.Arithmetic.Roth.Positivity.IsClassForm ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsRecList = @_root_.Arithmetic.Roth.Positivity.IsRecList ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantModulus = @_root_.Arithmetic.Roth.Positivity.dominantModulus ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantIndices = @_root_.Arithmetic.Roth.Positivity.dominantIndices ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantPart = @_root_.Arithmetic.Roth.Positivity.dominantPart ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantDegree = @_root_.Arithmetic.Roth.Positivity.dominantDegree ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantLead = @_root_.Arithmetic.Roth.Positivity.dominantLead ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantCount = @_root_.Arithmetic.Roth.Positivity.dominantCount ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass = @_root_.Arithmetic.Roth.Positivity.IsStableClass ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass = @_root_.Arithmetic.Roth.Positivity.IsOscillatingClass ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsCriticalClass = @_root_.Arithmetic.Roth.Positivity.IsCriticalClass ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsTameClass = @_root_.Arithmetic.Roth.Positivity.IsTameClass ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassesSatisfy = @_root_.Arithmetic.Roth.Positivity.ClassesSatisfy ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists = @_root_.Arithmetic.Roth.Positivity.ClassFormExists ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount = @_root_.Arithmetic.Roth.Positivity.ClassFormCount ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith = @_root_.Arithmetic.Roth.Positivity.SignThresholdWith ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdEffective = @_root_.Arithmetic.Roth.Positivity.SignThresholdEffective ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyWith = @_root_.Arithmetic.Roth.Positivity.ClassDichotomyWith ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyEffective = @_root_.Arithmetic.Roth.Positivity.ClassDichotomyEffective ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityDecisionOn = @_root_.Arithmetic.Roth.Positivity.PositivityDecisionOn ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.UltimatePositivityDecisionOn = @_root_.Arithmetic.Roth.Positivity.UltimatePositivityDecisionOn ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityStableOrOscillating = @_root_.Arithmetic.Roth.Positivity.PositivityStableOrOscillating ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant = @_root_.Arithmetic.Roth.Positivity.PositivitySimpleDominant ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityTame = @_root_.Arithmetic.Roth.Positivity.PositivityTame ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityOrderFive = @_root_.Arithmetic.Roth.Positivity.PositivityOrderFive :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SkolemPositivityProof.statement_eq_proof_type :
    SkolemPositivity.Statement = ((type_of% @Arithmetic.Roth.Positivity.classFormExists) ∧
      (type_of% @Arithmetic.Roth.Positivity.classFormCount) ∧
      (type_of% @Arithmetic.Roth.Positivity.signThresholdEffective_unconditional) ∧
      (type_of% @Arithmetic.Roth.Positivity.positivityStableOrOscillating) ∧
      (type_of% @Arithmetic.Roth.Positivity.positivityTame) ∧
      (type_of% @Arithmetic.Roth.Positivity.positivitySimpleDominant) ∧
      (type_of% @Arithmetic.Roth.Positivity.positivityOrderFive) ∧
      (type_of% @Arithmetic.Roth.Positivity.simpleListDominant) ∧
      (type_of% @Arithmetic.Roth.Positivity.positivitySimple) ∧
      (type_of% @Arithmetic.Roth.Positivity.ultimatePositivitySimple)) :=
  rfl

theorem SkolemPositivityProof.theoremProved : SkolemPositivity.Statement :=
  ⟨@Arithmetic.Roth.Positivity.classFormExists,
    @Arithmetic.Roth.Positivity.classFormCount,
    @Arithmetic.Roth.Positivity.signThresholdEffective_unconditional,
    @Arithmetic.Roth.Positivity.positivityStableOrOscillating,
    @Arithmetic.Roth.Positivity.positivityTame,
    @Arithmetic.Roth.Positivity.positivitySimpleDominant,
    @Arithmetic.Roth.Positivity.positivityOrderFive,
    @Arithmetic.Roth.Positivity.simpleListDominant,
    @Arithmetic.Roth.Positivity.positivitySimple,
    @Arithmetic.Roth.Positivity.ultimatePositivitySimple⟩

theorem SkolemPositivityProof.row :
    SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple =
      (type_of% @Arithmetic.Roth.Subspace.positivityDecision) :=
  rfl

theorem SkolemPositivityProof.implies (h : SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant)
    (b : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant) :
    type_of% @Arithmetic.Roth.Subspace.positivityDecision :=
  SkolemPositivityProof.row.mp (Exists.elim h.1 fun f hf =>
    ⟨f, hf.1, fun a init hs => hf.2 a init (b a init hs).1 (b a init hs).2⟩)
