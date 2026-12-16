import Statements.UniformBombieriLang
import P.TranscendenceValuations.CurvePlaces.Count2

theorem UniformBombieriLangProof.definitions_agree :
    @UniformBombieriLang.DynamicalSetting.Closed = @_root_.DynamicalSetting.Closed ∧
    @UniformBombieriLang.DynamicalSetting.Irred = @_root_.DynamicalSetting.Irred ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Lang = @_root_.UniformPoints.PointBounds.Lang ∧
    @UniformBombieriLang.BirationalTypes.Regular = @_root_.GT.Regular ∧
    @UniformBombieriLang.BirationalTypes.GeneralType = @_root_.GT.GeneralType ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight = @_root_.UniformBounds.GeneralPosition.CutOutInWeight ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.Dominates = @_root_.UniformBounds.GeneralPosition.Dominates ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.points = @_root_.UniformBounds.GeneralPosition.points ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Uniformly = @_root_.UniformPoints.PointBounds.Uniformly ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Uniform = @_root_.UniformPoints.PointBounds.Uniform ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Count = @_root_.UniformPoints.PointBounds.Count :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem UniformBombieriLangProof.statement_eq_proof_type : UniformBombieriLang.Statement = ((type_of% @UniformPointBoundProofs.uniform) ∧ (type_of% @UniformPointBoundProofs.lang) ∧ (type_of% @UniformPointBoundProofs.count)) :=
  rfl

theorem UniformBombieriLangProof.theoremProved : UniformBombieriLang.Statement :=
  UniformBombieriLangProof.statement_eq_proof_type.mpr ⟨UniformPointBoundProofs.uniform, UniformPointBoundProofs.lang, UniformPointBoundProofs.count⟩
