module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory

theorem hEval_4 (argumentInProof_123 : PrimePeriodPairCondition_2) (argumentInProof_121 : CorollariesCondition_210)
    (hEval : CorollariesCondition_149) (logHeightInProof_12 : PrimesSubNormFinrankData) (modelCondition_11 : CorollariesCondition_123)
    (dualInProof_77 : PrimeMvPolynomialCondition_46) (argumentInProof_102 : IntermediateFieldAlgebraicCondition_6) (skelInProof_8 : CorollariesCondition_232)
    (hquotInProof_2 : LogEvalIffCondition) (argumentInProof_93 : CorollariesCondition_141) : CorollariesCondition_77 :=
  fun wittVector_118 weierstrassPInProof_14 => argumentInProof_93 wittVector_118 weierstrassPInProof_14 (hEval argumentInProof_123 (argumentInProof_121 argumentInProof_123)) (modelCondition_11 logHeightInProof_12)
    (skelInProof_8 argumentInProof_102 dualInProof_77) hquotInProof_2

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory
