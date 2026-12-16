module
public import P.SerreUniformityBounds.MultiplicityEstimates.CorollariesCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.ToAffinePointTheory

theorem corollariesInProof_220 (argumentInProof_88 : CorollariesCondition_263) (rpowNonneg_2 : PeriodPairLatticeCondition_20)
    (hCompInProof_13 : PeriodPairLatticeCondition_19) (hAdd : WeierstrassCurveAlgebraicCondition) (argumentInProof_48 : CorollariesCondition_243)
    (argumentInProof_107 : CorollariesCondition_226) (argumentInProof_2 : CorollariesCondition_238) (argumentInProof_26 : IntermediateFieldAlgebraicCondition_5)
    (argumentInProof_85 : CorollariesCondition_120) : CorollariesCondition_92 := by
  intro hU pointInProof_17 hTB hSA
  exact argumentInProof_85 hU rpowNonneg_2 hCompInProof_13 (argumentInProof_2 hSA) argumentInProof_26
    (argumentInProof_107 (argumentInProof_88 pointInProof_17) (argumentInProof_48 hU pointInProof_17 hTB) hAdd)

end Corollaries.EllipticTranscendence.ToAffinePointTheory
