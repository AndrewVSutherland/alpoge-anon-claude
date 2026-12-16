import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition

namespace Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

theorem valDual (h1 : EndConditionCondition_2) (h2 : GroundCondition_15) (h3 : GroundCondition_16) (h4 : ArithmeticCondition_39) (h5 : GroundCondition) (h6Impl : FinrankConditionCutOutInWeight_2)
    (h7 : GroundCondition_17) (h8Impl : GroundCondition_30) (h9Impl : GroundValConditionCondition_3) (h10Impl : GroundValConditionCondition) (h11Impl : GroundValConditionCondition_2) (h12 : ValConditionGroundCondition)
    (h13 : AbcRelativeFixedDegreeCondition) (depCondition_6 : ValCondition_7) (depInProof_131 : GroundCondition_9) (expInProof_148 : GroundCondition_4) (depInProof_132 : GroundCondition_3) (memComplSingletonIff_4 : FinrankConditionCutOutInWeight)
    (memComplSingletonIff_6 : GroundCondition_33) (memComplSingletonIff : GroundCondition_2) (h21 : GroundCondition_13) (G : GroundImpl) (K : ValuationSubringOverCondition_2) :
    SpaceContinuousOnCondition ∧ (GenusConditionEtaleCoordinates_2 → GenusConditionSubmoduleCondition) :=
  have ev := h1 G.aevalEqAlgebraMap
  have existsCastSubmatrix := h2 G.aevalEqAlgebraMap K.skel ev
  have rr := h3 G.aevalEqAlgebraMap K.skel existsCastSubmatrix
  have re := h4 G K
  have grImpl := h7 G K
  have cn := h8Impl G K grImpl
  have arrGt := h10Impl G K re cn (h9Impl G K grImpl) rr
  have mv := h12 G.aevalEqAlgebraMap
  ⟨⟨arrGt.1, rr, arrGt.2, h11Impl G K grImpl cn, ev, existsCastSubmatrix, re, h6Impl G K existsCastSubmatrix re (h5 G K), grImpl, cn, mv⟩, fun N =>
    have nu := depInProof_132 G K N cn
    have hb := memComplSingletonIff_6 G mv (h13 G.spanRange_3) nu memComplSingletonIff_4
    h21 G mv (h13 G.spanRange_3) (expInProof_148 G K N cn (depCondition_6 G.aevalEqAlgebraMap) (depInProof_131 G K.gaussSum)) nu memComplSingletonIff_4 hb (memComplSingletonIff G mv nu hb)⟩

end Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory
