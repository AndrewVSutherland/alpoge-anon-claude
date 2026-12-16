import P.CurvesOverFunctionFields.ChernInequality.ArithmeticGenusCondition
import P.CurvesOverFunctionFields.ChernInequality.Arithmetic
import P.CurvesOverFunctionFields.ChernInequality.GenusConditionEtaleCoordinates
import P.CurvesOverFunctionFields.ChernInequality.Variants
import P.CurvesOverFunctionFields.ChernInequality.GroundVariants

namespace Arithmetic.FunctionFieldCurves.VariantsImpl

theorem done (h : SubmoduleZModSubfieldModulesData) : FrameCondition_6 ∧ GenusFrameCondition_3 ∧ GenusConditionCondition ∧ NormValuationMeanVData ∧ SubgroupCoreConditionCondition :=
  have c := h.aevalEqAlgebraMap
  have a := h.spanRange_3 c
  have G : GroundImpl := ⟨c, a, h.heightInProof_16 c a⟩
  have K := h.loc G
  have W := (h.formsImpl G K).1
  have m := (h.groundInProof G K W).1
  have r := h.factorialConditionMonicCondition
  ⟨frameCondition_3 a, arithmeticInProof_236 (frameCondition_3 a) r.intermediateFieldAlgebraicNumbers r.connected,
    meanDegree_4 c a m W.formsImpl W.heightInProof_11 r.toLexInProof_2 r.intermediateFieldAlgebraicNumbers r.heightInProof_2 (variantsInProof_3 c m W.formsImpl W.heightInProof_11 r.connected)
      (groundVariants G K (h.nodal G K W m).2), a, W.formsImpl⟩

end Arithmetic.FunctionFieldCurves.VariantsImpl
