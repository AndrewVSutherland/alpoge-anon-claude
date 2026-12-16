import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.TrdegIntermediateFields.ValuationBound
set_option autoImplicit false

namespace UniformPoints.hPowIdentityIdentity.W

theorem subgroupInProof_5 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (aevalEqPolynomial : UniformBounds.SubmoduleAnalyticOnNhdCondition) : UniformPoints.W.AddSubgroupRowCondition := fun _ _ _ _ _ _ fg _ _ _ _ _ δ ⟨_, _, _, d, m⟩ =>
  ⟨fun R a t h x _ => (valuationBound_36 vEqZero uniformBounds aevalEqPolynomial fg d δ fun j n => (h _ (h _ (a _ (m j n))).2).1).1 R t h x,
    fun β b0Impl b1Impl a => (valuationBound_36 vEqZero uniformBounds aevalEqPolynomial fg d δ fun j n => a _ (m j n)).2 β b0Impl b1Impl⟩

end UniformPoints.hPowIdentityIdentity.W
