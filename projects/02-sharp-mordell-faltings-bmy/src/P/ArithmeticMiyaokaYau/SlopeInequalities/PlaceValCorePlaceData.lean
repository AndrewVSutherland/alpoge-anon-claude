import P.CanonicalClassInequality.LatticeChernInequality.ValDual
import P.ArithmeticMiyaokaYau.WronskianConditions.ValDual
import P.CurvesOverFunctionFields.ChernInequality.HGGIndepHspanHsize
import P.ArithmeticMiyaokaYau.BranchFrames.ValDual
import P.ArithmeticMiyaokaYau.SlopeInequalities.ValDual
import P.ArithmeticMiyaokaYau.PlaceIntegrality.DomIntegralIdentityFinFaceData
import P.CanonicalClassInequality.IntersectionPairing.ValDual
import P.CanonicalClassInequality.NodeLengthInequality.ValDual

namespace Arithmetic.Parshin

open FunctionFieldCurves PluricanonicalDegree

structure NumberFieldHeightOneSpectrum : Prop where
  valDualIndex : ModelConditionCondition_5
  line : SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData
  inter : SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → ArithmeticConditionCondition_7
  detCondition : SchemeBranchSmoothCurveIntegralData → ModelConditionCondition_5 → BasisSubmoduleCondition ∧ BasisBoundConditionCondition
  sheaf : SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → SubElimCondition.CharZeroIntermediateFieldCondition_10 → ArithmeticConditionCondition_7 → BasisSubmoduleCondition → BasisBoundConditionCondition → MvPolynomialIsHomogeneousCondition_6
  val : CardInjectiveSupportMonomialPrimes → FrameDerivationCondition → NodalReduction.IsAlgebraicValuationCondition_2 → NodalReduction.FramePlaceCondition → Val.ModelCondition
  cert : Loc.BallEtaleSizedIteratesData → LocalImpl

structure PlaceValCorePlaceData : Prop where
  place : NumberFieldPlaceCondition
  hMap_289 : NumberFieldPlaceCondition → CoordsPoleUnitAbsoluteValueData
  valInProof_3 : CardInjectiveSupportMonomialPrimes → NumberFieldPlaceCondition → Val.ModelCondition → CoordsPoleUnitAbsoluteValueData → FormInfFinDimData
  core : CardInjectiveSupportMonomialPrimes → NumberFieldPlaceCondition → CoordsPoleUnitAbsoluteValueData → FormInfFinDimData → PluricanonicalDegree.Core
  term : NormValuationMeanVData → NodalReduction.IsAlgebraicValuationCondition_2 → Val.ModelCondition → NumberFieldPlaceCondition → ModuliHeights.Dual → SpecialisationHeights.ModelCondition
  cardBound : CardInjectiveSupportMonomialPrimes → NodalReduction.FramePlaceCondition → Val.ModelCondition → UnivFilterCondition.ModelCondition
  data : SchemeBranchSmoothCurveIntegralData → GenusConditionCondition → Val.ModelCondition → NumberFieldPlaceCondition → SpecialisationHeights.ModelCondition → UnivFilterCondition.ModelCondition → LocalImpl → MvPolynomialIsHomogeneousCondition_6 → DimCondition ∧ OddMvPolynomialCondition
  addSubgroupInProof_22 : NumberFieldPlaceCondition → CoordsPoleUnitAbsoluteValueData → PluricanonicalDegree.SpaceContinuousOnCondition → PluricanonicalDegree.Core → IntermediateFieldAdjoinCondition_3 →
    (DimCondition → NumberFieldWeierstrassCurveCondition_5) ∧ (OddMvPolynomialCondition → NumberFieldFinrankCondition_44)

theorem NumberFieldHeightOneSpectrum.bGt (g : NumberFieldHeightOneSpectrum) (k : SchemeBranchSmoothCurveIntegralData) : Val.ModelCondition := g.val k.aevalEqAlgebraMap k.pairing k.heightInProof_3 k.heightInProof

theorem NumberFieldHeightOneSpectrum.smoothHypersurfacesExplicitBounds (g : NumberFieldHeightOneSpectrum) (k : SchemeBranchSmoothCurveIntegralData) (s : SubElimCondition.CharZeroIntermediateFieldCondition_10) : MvPolynomialIsHomogeneousCondition_6 :=
  g.sheaf k (g.line k) s (g.inter k (g.line k)) (g.detCondition k g.valDualIndex).1 (g.detCondition k g.valDualIndex).2

theorem differentialEqAevalAeval (g : NumberFieldHeightOneSpectrum) (a : PlaceValCorePlaceData) (k : SchemeBranchSmoothCurveIntegralData) (n : GenusConditionCondition) (u : ModuliHeights.Dual) (s : SubElimCondition.CharZeroIntermediateFieldCondition_10)
    (d : IntermediateFieldAdjoinCondition_3) : NumberFieldWeierstrassCurveCondition_5 ∧ NumberFieldFinrankCondition_44 :=
  have v := g.bGt k
  have m := a.hMap_289 a.place
  have c := a.valInProof_3 k.aevalEqAlgebraMap a.place v m
  have r := a.data k n v a.place (a.term k.spanRange_3 k.heightInProof_3 v a.place u) (a.cardBound k.aevalEqAlgebraMap k.heightInProof v)
    (g.cert (Loc.hGGIndepHspanHsize k (g.line k) v)) (g.smoothHypersurfacesExplicitBounds k s)
  have e := a.addSubgroupInProof_22 a.place m c.form (a.core k.aevalEqAlgebraMap a.place m c) d
  ⟨e.1 r.1, e.2 r.2⟩

end Arithmetic.Parshin
