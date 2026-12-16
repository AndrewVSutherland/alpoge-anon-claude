import P.CurvesOverFunctionFields.ChernInequality.ArithmeticGenusCondition
import P.CurvesOverFunctionFields.RiemannRoch.Arithmetic2
import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterRuleZeta
import P.CurvesOverFunctionFields.SemistableReduction.Done
import P.CurvesOverFunctionFields.LocalNodalReduction.Done
import P.CurvesOverFunctionFields.PluriformReduction.Done
import P.CurvesOverFunctionFields.NodalModelStabilization.Done
import P.CurvesOverFunctionFields.LieDerivativeTraces.Done
import P.CurvesOverFunctionFields.LieDerivativeTraces.Done2
import P.CurvesOverFunctionFields.SlopeInequality.Done
import P.CurvesOverFunctionFields.AutomorphismAge.Done
import P.CurvesOverFunctionFields.AdelicNormedSpaces.Done
import P.CurvesOverFunctionFields.FieldOfModuli.Done
import P.CurvesOverFunctionFields.RepartitionDuality.Done
import P.CurvesOverFunctionFields.ChernInequality.Done

namespace Arithmetic.FunctionFieldCurves

theorem detGtFromBlocks : SubmoduleZModSubfieldModulesData :=
  ⟨arithmeticInProof_166, commonInterRuleZeta, fun c a => (NodalReduction.done c a).2.2, LocalImpl.done, VertexZpowNeZeroTheory.done, SkelParTheory.done,
    fun G _ _ _ => ⟨(NodalReduction.done G.aevalEqAlgebraMap G.spanRange_3).2.1, (NodalReduction.done G.aevalEqAlgebraMap G.spanRange_3).1⟩, LieDerivativeTraces.done, Height.done,
    SlopeInequality.done, AutomorphismAge.done, Pair.done, FieldOfModuli.done⟩

theorem factorialConditionMonicCondition : ArithmeticGenusCondition := detGtFromBlocks.factorialConditionMonicCondition

open FieldOfModuli in
theorem evalEqPow : PointsImpl.SchemeBranchSmoothCurveIntegralData :=
  have c := arithmeticInProof_166
  have p := factorialConditionMonicCondition.pairing
  have a := toAlgebraAlgebraMap_4 c
  have e : ArithmeticSubringConditionCondition := ⟨a, hCHlength c a, hlPlace c a (hCHlength c a), unfoldCharZero c arithmeticSubringCondition_2 a⟩
  ⟨c, p, arithmeticSubringCondition_2, infinitePlaceEmbeddingIdentity c, e, arithmeticSubringCondition c, fJInProof e, hflatCharZero c toFunPowerSeries, coreCondition_28 c p, coreCondition_30 c p,
    coreCondition_29 (hjRange c arithmeticSubringCondition_2 e) (arithmeticSubringCondition c), intermediateFieldInclusion_4⟩

theorem genusNotMemGoodReduction : PointsImpl.FrameDerivationConditionCondition ∧ PointsImpl.FilterConditionCondition_7 ∧ PointsImpl.FilterConditionIntermediateField ∧ FilterConditionLogBoundCondition := PointsImpl.done evalEqPow factorialConditionMonicCondition.bound

end Arithmetic.FunctionFieldCurves
