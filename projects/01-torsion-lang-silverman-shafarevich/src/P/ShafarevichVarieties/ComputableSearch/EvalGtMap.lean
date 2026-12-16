import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.MXMulPderivMonomial

set_option autoImplicit false
namespace ProjectiveVarieties.E
open EffectiveDefinability.NotForallNotIffDefTheory hcoordEach

theorem evalGtMap : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition := fun o =>
  ⟨fun _ _ _ _ t => ⟨fun _ h => insertMembership_4 o.toSchemeBranchSmoothCurveIntegralData t h, fun _ _ _ hZImpl h hb =>
      ⟨rNeAlgebraMap o.toSchemeBranchSmoothCurveIntegralData t hZImpl h, analyticAtGtPolynomial o.toSchemeBranchSmoothCurveIntegralData (totalDegreeGt_2 o.toSchemeBranchSmoothCurveIntegralData t h hb) (rNeAlgebraMap o.toSchemeBranchSmoothCurveIntegralData t hZImpl h), hom o.toSchemeBranchSmoothCurveIntegralData t h hb, evalGt o.toSchemeBranchSmoothCurveIntegralData t h⟩⟩,
    fun _ _ _ _ t _ _ hN hH _ _ _ hZImpl hb hf => mvPolynomialEqSum o.toSchemeBranchSmoothCurveIntegralData (fractionRingSubring o.toSchemeBranchSmoothCurveIntegralData hN) t hb hH hZImpl hf,
    fun _ _ _ _ t _ _ _ hN hb h => totalDegreeGt o.toSchemeBranchSmoothCurveIntegralData (fractionRingSubring o.toSchemeBranchSmoothCurveIntegralData hN) t hb h⟩

end ProjectiveVarieties.E
