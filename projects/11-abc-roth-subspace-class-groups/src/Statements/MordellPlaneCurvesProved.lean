import Statements.MordellPlaneCurves
import P.SmallPlaneModels.PlaneModelReduction.MordellPlaneCurves

theorem MordellPlaneCurvesProof.definitions_agree :
    @MordellPlaneCurves.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers = @_root_.Arithmetic.PlaneModel.AlgebraicNumbers ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Place = @_root_.Arithmetic.PlaneModel.Place ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Genus = @_root_.Arithmetic.PlaneModel.Genus ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight = @_root_.Arithmetic.PlaneModel.HasLargeHeight :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem MordellPlaneCurvesProof.statement_eq_proof_type :
    MordellPlaneCurves.Statement = (type_of% @ExplicitBounds.CurveHeights.mordellPlaneCurves) :=
  rfl

theorem MordellPlaneCurvesProof.theoremProved : MordellPlaneCurves.Statement :=
  @ExplicitBounds.CurveHeights.mordellPlaneCurves
