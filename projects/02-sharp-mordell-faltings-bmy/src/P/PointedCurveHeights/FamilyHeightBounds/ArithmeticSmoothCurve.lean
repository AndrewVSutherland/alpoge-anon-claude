import P.PointedCurveHeights.FamilyHeightBounds.Kernel
import P.PointedCurveHeights.FamilyHeightBounds.EquivPermHrestHj
import P.PointedCurveHeights.FamilyHeightBounds.LtOrGtOfNePowDistinctCoeff
import P.PointedCurveHeights.FamilyHeightBounds.GenericPointInProofFlat
import P.PointedCurveHeights.FamilyHeightBounds.Point
import P.PointedCurveHeights.FamilyHeightBounds.IsPushoutLeAntisymm
import P.PointedCurveHeights.FamilyHeightBounds.HahnSeriesOrder
import P.PointedCurveHeights.FamilyHeightBounds.Field
import P.PointedCurveHeights.FamilyHeightBounds.SubmoduleToSubring
import P.PointedCurveHeights.FamilyHeightBounds.PowersChain
import P.PointedCurveHeights.FamilyHeightBounds.Reindex
import P.PointedCurveHeights.FamilyHeightBounds.PresheafStalk
import P.PointedCurveHeights.FamilyHeightBounds.KaehlerDifferentialHaveI
import P.PointedCurveHeights.FamilyHeightBounds.OrderIff
import P.PointedCurveHeights.FamilyHeightBounds.LaurentSeriesTprod
import P.PointedCurveHeights.FamilyHeightBounds.BijectiveLinearMap
import P.PointedCurveHeights.FamilyHeightBounds.InjectivePointHcardModule
import P.PointedCurveHeights.FamilyHeightBounds.SubmoduleOver
import P.PointedCurveHeights.FamilyHeightBounds.HahnSeries
import P.PointedCurveHeights.FamilyHeightBounds.Chart
import P.PointedCurveHeights.ExpansionRingsOfCurves.RatFunc

namespace Arithmetic.SmoothCurve

theorem submoduleSubfield_12 : BranchData where
  branchInProof_4 := hcountCountable
  branchInProof_12 := sIdentityPts
  branchInProof_11 := hDKaehlerDifferential
  branchInProof_18 := arithmeticSmoothCurve_6
  branchInProof_15 := bijectiveLinearMap
  branchInProof_16 := ltOrGtOfNePowDistinct
  branchInProof_24 := kaehlerDifferentialHaveI
  branchInProof_8 := powersChain
  branchInProof_14 := submoduleToSubring_2
  branchInProof_10 := submoduleOver
  branchInProof_6 := isAlgebraicIntermediateField_10
  branchInProof_13 := orderIff_5
  branchInProof_3 := isPushoutLeAntisymm
  branchInProof_5 := hahnSeries
  branchInProof_9 := genericPointInProof
  branchInProof_22 := injectivePointHcard
  branchInProof_20 := fieldInProof_11
  branchInProof_23 := perfectFieldIsAlgebraic
  branchInProof_21 := hahnSeries_2
  branchInProof_25 := equivPermHrestHj

theorem submoduleSubfieldTop : BranchData_2 := submoduleSubfield_12.top (mapZeroBeforeSingle.compactnessRegSpecialise (filterInProof_2.before filterGenus))

theorem arithmeticSmoothCurve_2 : NumberFieldSmoothCurveCondition_26 := submoduleSubfieldTop.arithmeticSmoothCurve_2

theorem arithmeticSmoothCurve : PerfectFieldIsAlgebraicCondition := submoduleSubfieldTop.arithmeticSmoothCurve

theorem arithmeticSmoothCurve_3 : NumberFieldSmoothCurveCondition_23 := submoduleSubfieldTop.arithmeticSmoothCurve_3

end Arithmetic.SmoothCurve
