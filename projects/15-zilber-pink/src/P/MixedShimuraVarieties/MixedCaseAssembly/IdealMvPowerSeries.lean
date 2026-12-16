import P.MixedShimuraVarieties.LieAlgebraLifts.SubMembershipValuationPrimes
import P.MixedShimuraVarieties.MixedSiegelBounds.CutOutInWeight2

set_option autoImplicit false
namespace MixedShimura
open PureShimura
structure idealMvPowerSeries : Prop where
  (t2 : AdelicGaloisAction.T2Impl) (t3Impl : AdelicGaloisAction.SpanBoundArithmeticActionCondition) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (ltOfLeOfNeSubAddCancel : AdelicGaloisAction.PrimesIntegralIdentityCondition) (atlas : OptimalSubvarieties.UniformizingMaps.SymCondition) (en : OptimalSubvarieties.UniformizingMaps.SubfieldAddSubmonoidCondition) (autExpIdentity : G.MatrixCondition_13)
  (monoLeRfl_3 : OptimalSubvarieties.ThetaGaloisOrbits.NumberFieldLieCondition) (betaTriMem : OptimalSubvarieties.ThetaGaloisOrbits.SubringNumberFieldCondition_2) (aevalIff_29 : OptimalSubvarieties.ThetaGaloisOrbits.NumberFieldIsAlgebraicCondition_2) (valuationBoundImage : Z.IdealIdentityAlgebraicNumbers) (plus : Z.AlgebraicNumbersCondition_4) (subMembership : Z.SubringSubCondition) (overSpec : Z.FiniteDimensionalFinrankCondition) (adjoinIffSubmodule : Z.PrimeOddCondition)
  (toRingHomAlgebraMap : Z.NumberFieldValuationSubringCondition_3) (contDiffAtGtFderiv : ∀ S, H.SubmoduleSubringCondition S) (ofRealIdentity : ∀ S, ContainsSpecialLinearCondition S → ToRCondition S) (continuousLinearMapProj : MonodromyBounds.MatrixContainsSpecialLinearCondition) (aevalIff_3 : ∀ (S : EvenAevalIdentityValuationData) D, H.ExpSymCharZeroCondition (S.C D)) (fill : SiegelModularVarieties.IdealMvPolynomialCondition_4)
end MixedShimura
