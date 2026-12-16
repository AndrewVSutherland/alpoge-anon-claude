import P.CurvesOverFunctionFields.NodalModelStabilization.Count

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

theorem valDual (h1 : BirationalLiftConditionCondition) (h2 : GroundCoreConditionCondition_2) (h3 : GroundCoreConditionCondition) (h4 : FilterConditionFreeRingCondition) (h5 : CoreCondition_4) (h6Impl : UniformCondition)
    (h7 : GroundCondition_24) (h8Impl : GroundCondition_25) (h9Impl : GroundCondition_20) (h10Impl : GroundCondition_18) (h11Impl : GroundCondition_14) (h12 : GroundCondition_19)
    (h13 : GroundCondition_27) (depCondition_6 : GroundCondition_32) (depInProof_131 : GroundCondition_5) (expInProof_148 : GroundCondition_21) (depInProof_132 : GroundCondition_23) (memComplSingletonIff_4 : GroundCondition_7)
    (memComplSingletonIff_6 : GroundCondition_12) (memComplSingletonIff : GroundCondition_8) (h21 : GroundCondition_28) (memComplSingletonIff_2 : GroundCondition_26) (h23 : GroundCondition_6) (zModCastHom_3 : CanonConditionSpanConditionCondition)
    (memComplSingletonIff_5 : GroundCountCondition) (memComplSingletonIff_7 : GroundCountCondition_2) (memComplSingletonIff_3 : CountCondition_2) (pointsInProof_14 : LiftCountCondition) (pointsInProof_17 : CountGroundCondition_3) (hPowBound_74 : CountGroundCondition_2)
    (h31 : ArithmeticAbelianHeightsCondition_19) (h32 : GroundCondition_29) (famCondition_2 : GroundCondition_11) (ltTransPolynomialIdentityLt : GroundCondition_10) (dualCondition_5 : GroundCondition_22) (pointsInProof_13 : GroundCondition_31)
    (pointsInProof_16 : CountGroundCondition) (G : GroundImpl) (K : ValuationSubringOverCondition_2) (W : SpaceContinuousOnCondition) :
    SkelGaussSumVertexParData ∧ TopIdentityCondition ∧ (MvPolynomialIsPreconnectedCondition → GenusConditionEtaleCoordinates_2 → GenusConditionEtaleCoordinates) :=
  have starIdentity_2 := h1 G K W
  have ac := h5 G K (h2 G K) (h4 G K starIdentity_2 (h3 G K W))
  have auxTerm := h7 G K starIdentity_2
  have ins := expInProof_148 (h8Impl G K (h6Impl G.aevalEqAlgebraMap) auxTerm) h12 ltTransPolynomialIdentityLt (h13 G K auxTerm (h11Impl G K (h10Impl G K))) (depCondition_6 G K (h9Impl G K auxTerm))
    (depInProof_131 G K)
  have re := depInProof_132 K.skel
  have st := memComplSingletonIff_4 G K
  have ta := memComplSingletonIff_6 G K W
  have comapInProof := zModCastHom_3 G K (memComplSingletonIff_2 G K ta (h21 G K W st (memComplSingletonIff G K ta))) (h23 K.skel) (pointsInProof_13 G K st (dualCondition_5 G K))
  have ha := memComplSingletonIff_5 G K
  have subIsSymm := memComplSingletonIff_7 G K ac auxTerm ha
  have hvImpl := memComplSingletonIff_3 ins ha subIsSymm
  ⟨⟨K.skel, K.gaussSum, K.vertex, K.coord, K.factor, K.split, K.inside, K.middle, K.parInProof_4, K.degree, K.fill,
    K.move, ac, K.parInProof, W.gEqInl, W.chains⟩, famCondition_2 G K W (h32 G K auxTerm ins re comapInProof),
    fun c n => h31 K n re hvImpl (pointsInProof_17 K c comapInProof subIsSymm) (hPowBound_74 K c re comapInProof subIsSymm hvImpl (pointsInProof_14 K.skel) (pointsInProof_16 K.skel))⟩

end Arithmetic.FunctionFieldCurves.SkelParTheory
