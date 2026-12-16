import P.MixedShimuraVarieties.MixedShimuraBounds.ThreePos
import P.MixedShimuraVarieties.MixedShimuraBounds.LeAddRightLeTrans

set_option autoImplicit false
namespace MixedShimuraBounds.EqFalseIffHqTheory
open PureShimura MixedShimura
theorem pderivEqZero_2 (pd : AdelicGaloisAction.divisorsImageImage) (F : ℕ → ℕ) (g : PureShimuraBounds.submoduleCompletion F) : SubgroupZModSubringCondition F := fun D D' R a b =>
  let ⟨E, e, h⟩ := pd D D'; ⟨E, e, h, ofNatLeSubringMono (MixedShimuraBounds.OfNatLeMemConnectedComponentInTheory.leAddRightLeTrans h a b) (PureShimuraBounds.K.subgroupEquivEval (PureShimuraBounds.K.monoMvPolynomial g a.1) (R + R) 1)⟩
theorem conclusionInProof_6 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (l1 : LieMinpolyIdentityCondition) (valuationLtOne : OptimalSubvarieties.InfinitePlaceValuationCondition 8) (al : ModSpecTheory.MatrixOptCondition 8)
    (fa : ∀ S, ContainsSpecialLinearCondition S → ∀ g M, MixedSiegelBounds.subringInProof 8 g M → ∀ i : toLexInProof g M, Nonempty (AddSubgroupDiffDifferentiableData S i)) : CasesZeroCondition :=
  threePos a x y l1 valuationLtOne al fa (pderivEqZero_2 y.pd)
end MixedShimuraBounds.EqFalseIffHqTheory
