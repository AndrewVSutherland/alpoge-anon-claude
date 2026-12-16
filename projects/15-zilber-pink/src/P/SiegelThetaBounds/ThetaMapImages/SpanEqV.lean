import P.SiegelThetaBounds.ThetaMapImages.CompletionIdentity
import P.SiegelThetaBounds.ThetaMapImages.ImpRightMemUnionLeft
import P.SiegelThetaBounds.ThetaMapImages.SpanBound2
import P.SiegelThetaBounds.ThetaMapImages.SingleIdentityCompletionIdentity
import P.SiegelThetaBounds.ThetaMapImages.SingleIdentityContainsSpecial
import P.SiegelThetaBounds.ThetaMapImages.DetLog
import P.SiegelThetaBounds.ThetaMapImages.NatCastMem
import P.SiegelThetaBounds.ThetaMapImages.IdealLeTrans

set_option autoImplicit false
namespace PureShimuraBounds.IdealMvPolynomialCondition_6
open PureShimura PureShimura.H

theorem vEqAlgebraicIndependent (q : SubringMvPolynomialCondition_3) (h : MvPolynomialAevalCondition_10) : RangeGenCondition := SubringClassBasTheory.singleIdentityCompletionIdentity singleIdentity idealEqLog completionIdentity idealMvPowerSeries.subringMembershipPolynomial q h
theorem detLog (s : SubringSpanBoundCondition) (h : MvPolynomialAevalCondition_10) (t : ForAllDataIsLocalRingCondition) (p : ForAllDataValuationSubringCondition) : IsCompactSpanBoundCondition := TowEqFalseIffTheory.EqFalseIffHqTheory.detLog idealEqLog s h t p IsPrimeMvPolynomialCondition.algebraicIndependent
theorem commuteRefl (q : SubringMvPolynomialCondition_3) (h : MvPolynomialAevalCondition_10) (s : SubringSpanBoundCondition) (c : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldValuationSubringCondition) (g : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCardCondition_5) : arithmeticActionSubring true := U.singleIdentityContainsSpecial singleIdentity idealMvPowerSeries.idealLeTrans (vEqAlgebraicIndependent q h) s c g
theorem spanEqV (q : SubringMvPolynomialCondition_3) (h : MvPolynomialAevalCondition_10) (s : SubringSpanBoundCondition) (t : ForAllDataIsLocalRingCondition) (p : ForAllDataValuationSubringCondition) (b : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldFinrankCondition_2) (g : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCardCondition_5) : arithmeticActionSubring false :=
  spanBound_4 singleIdentity mulIdentityCard idealEqLog completionIdentity mono idealMvPowerSeries.idealLeTrans (vEqAlgebraicIndependent q h) (detLog s h t p) b g

end PureShimuraBounds.IdealMvPolynomialCondition_6
