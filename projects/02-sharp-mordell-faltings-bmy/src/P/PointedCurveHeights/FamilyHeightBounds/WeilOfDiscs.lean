import P.PointedCurveHeights.FamilyHeightBounds.Filter
import P.PointedCurveHeights.FamilyHeightBounds.ToAlgebraAlgebraMap
import P.PointedCurveHeights.FamilyHeightBounds.SlopeMax
import P.PointedCurveHeights.FamilyHeightBounds.AlgebraMapImpMap
import P.PointedCurveHeights.FamilyHeightBounds.MulPosPowPosMap
import P.PointedCurveHeights.FamilyHeightBounds.NumberFieldFieldCondition
import P.PointedCurveHeights.FamilyHeightBounds.AbsNormSubNormLeUpper
import P.PointedCurveHeights.FamilyHeightBounds.Isomorphic
import P.PointedCurveHeights.FamilyHeightBounds.AlgebraMapRingHom
import P.PointedCurveHeights.FamilyHeightBounds.SuccPosPairComm
import P.PointedCurveHeights.FamilyHeightBounds.ProCondition
import P.PointedCurveHeights.FamilyHeightBounds.ConvergentRootIff
import P.PointedCurveHeights.FamilyHeightBounds.LogTopFilterMap
import P.PointedCurveHeights.FamilyHeightBounds.ContinuousOnClosedBallConditionMove
import P.PointedCurveHeights.FamilyHeightBounds.ThreePair
import P.PointedCurveHeights.FamilyHeightBounds.MapAlgHomSubmoduleOf

namespace Arithmetic.SmoothCurve
open MilnorWood lamInProof

theorem weilOfDiscs : WeilOfDiscs :=
  have b := FamilyHeightBounds.locInProof_2 NodalFamilyLemmas.filterInProof_2 submoduleSubfield_10
  have rootIff := threePair b (maxIsAlgebraicZero b) succPosPairComm algebraMapRingHom_3 toAlgebraAlgebraMap_6
    (slopeMax (injectiveCongrAr algebraMapImpMap))
  have bGt := FamilyHeightBounds.filterInProof_2.restrictInProof_92 b
  reducePres_2
    (logTopFilterMap b (hahnSeries compactnessRegSpecialise (isPushoutLeAntisymm compactnessRegSpecialise))
      (submoduleSubfield_12.branchInProof_8 compactnessRegSpecialise b.powers b.chain)
      (submoduleSubfield_12.branchInProof_6 compactnessRegSpecialise b.powers b.chain b.fieldInProof_5
        (submoduleSubfield_12.branchInProof_10 compactnessRegSpecialise b.powers b.chain b.fieldInProof_5))
      (proCondition_2 b (DiscFormComparison.cellsHCring GenusImpl.NormalForms.framePre) DiscFormComparison.subalgebraHopen MarkedCurves.ValuationSubringSubfieldDerivation.filterInProof_2.clear rootIff))
    (lineTwoPosMap b (convergentRootIff b DiscFormComparison.subalgebraHopen rootIff)) (mulPosPowPosMap b)
    (valuationBoundCompactSpaceMap b bGt (FamilyHeightBounds.filterInProof_2.restrictInProof_78 b bGt
      (FamilyHeightBounds.filterInProof_2.restrictInProof_66 b (FamilyHeightBounds.filterInProof_2.restrictInProof_48 b) bGt)) (FamilyHeightBounds.filterInProof_2.restrictInProof_96 b))

theorem psiFibre : PsiFibre := locInProof_42 submoduleSubfield_10 NodalFamilyLemmas.filterInProof_2 splittingProperties

end Arithmetic.SmoothCurve
