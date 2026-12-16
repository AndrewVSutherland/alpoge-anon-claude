module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition2

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_2

theorem hclosureInProof (hS : PeriodPairLatticeCondition_7) (hT : CorollariesCondition_99)
    (hI : CorollariesCondition_257) (hF : CorollariesCondition_163) (hB : PrimeZModCondition_28) (hC : PrimeMatrixCondition_16)
    (hBD : CorollariesCondition_142) (hCD : CorollariesCondition_169) (hBC : CorollariesCondition_227) (hIntegrableGtMul : CorollariesCondition_196) :
    CorollariesCondition_50 := by
  intro hRankEqDim hBallMembership p _ Λ A hp hred finsuppSingle_53 hEqInProof_42
  have hclosureImpl := hF (hI hRankEqDim) (hT hBallMembership hS)
  rcases finsuppSingle_53 with ⟨ν, hν, rfl⟩ | ⟨J, hJImpl, rfl⟩
  · exact hBC hclosureImpl hB (hBD hBallMembership hS) p Λ ν hp hred hν fun μ hμ h => hEqInProof_42 μ hμ h
  · exact hIntegrableGtMul hclosureImpl hC (hCD hBallMembership hS) p Λ J hp hred hJImpl

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_2
