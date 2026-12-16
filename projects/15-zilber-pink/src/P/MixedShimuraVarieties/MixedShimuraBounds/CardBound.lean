import P.MixedShimuraVarieties.ThetaFormComparison.ScalarColumnImage2
import P.MixedShimuraVarieties.MixedLieSubalgebras.TMembership

set_option autoImplicit false
namespace MixedShimuraBounds.VecInjInvEqSymplecticInvTheory
theorem cardBound_12 (a : MixedShimura.SubmoduleFrameSubalgebraEmbGraphData) : KernelIsMarkovKernelCondition := fun _ _ _ => OptimalSubvarieties.B.RealDepData.baseVarMemSubgroup
  ⟨a.G.f.coeffX, a.G.f.submoduleMatrix_17, a.G.f.submoduleCondition_5, a.l.extInProof_7, a.l.extInProof_10, a.l.extInProof_8, a.l.extInProof_9, a.b.extInProof_26, a.b.hB1, a.b.conjInProof_41⟩
theorem cardBound_113 (a : MixedShimura.SubmoduleFrameSubalgebraEmbGraphData) (x : MixedShimura.LieCanonicalHeightsAddBoundGraphData) (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) (go : OptimalSubvarieties.InfinitePlaceValuationCondition 9) (F : ℕ → ℕ) (f : PureShimuraBounds.submoduleCompletion F) : FactorialCardCarrierCondition F :=
  factorialCos a x denIsIntegral go (cardBound_12 a) F f
end MixedShimuraBounds.VecInjInvEqSymplecticInvTheory
