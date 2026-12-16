import P.PointedCurveHeights.NodalFamilyLemmas.SzpiroCount
import P.PointedCurveHeights.FamilyHeightBounds.SubmoduleSubfield
import P.PointedCurveHeights.FamilyHeightBounds.OpensIsAffineOpen2Pow
import P.PointedCurveHeights.FamilyHeightBounds.ExistsIsTranscendenceBasisSuperset
import P.PointedCurveHeights.FamilyHeightBounds.InjTranscendentalAlgebraMapIff
import P.PointedCurveHeights.FamilyHeightBounds.FieldHf
import P.PointedCurveHeights.FamilyHeightBounds.ExistsEqAddOneOfNeZeroNe
import P.PointedCurveHeights.FamilyHeightBounds.Hyperfilter
import P.PointedCurveHeights.FamilyHeightBounds.ChartCover
import P.PointedCurveHeights.FamilyHeightBounds.DivDivCancelDivNeZeroIff
import P.PointedCurveHeights.FamilyHeightBounds.MemPresheaf
import P.PointedCurveHeights.FamilyHeightBounds.FlatEpiOfFlatOfSurjective
import P.PointedCurveHeights.FamilyHeightBounds.IsPullbackCategory
import P.PointedCurveHeights.FamilyHeightBounds.InjInjective
import P.PointedCurveHeights.FamilyHeightBounds.SubsingletonElim
import P.PointedCurveHeights.FamilyHeightBounds.SpecAlgebraMapTop
import P.PointedCurveHeights.FamilyHeightBounds.TopologicalSpaceOpens
import P.PointedCurveHeights.FamilyHeightBounds.PullHp
import P.PointedCurveHeights.FamilyHeightBounds.AlgebraMapToAlgebra
import P.PointedCurveHeights.FamilyHeightBounds.IsLocallyNoetherianLocallyOfFinite
import P.PointedCurveHeights.FamilyHeightBounds.FinitePlaceRange
import P.PointedCurveHeights.FamilyHeightBounds.ExistsEqAddOneHform
import P.PointedCurveHeights.FamilyHeightBounds.TopSpecIdentity
import P.PointedCurveHeights.FamilyHeightBounds.Ideal
import P.PointedCurveHeights.FamilyHeightBounds.PointsFactorial
import P.PointedCurveHeights.FamilyHeightBounds.MoveFib
import P.PointedCurveHeights.FamilyHeightBounds.Small
import P.PointedCurveHeights.FamilyHeightBounds.Points
import P.PointedCurveHeights.FamilyHeightBounds.ExistsNatGeHc
import P.PointedCurveHeights.FamilyHeightBounds.Gauge
import P.PointedCurveHeights.FamilyHeightBounds.MaxLeMaxLeft
import P.PointedCurveHeights.FamilyHeightBounds.OpensIsAffineOpenMul
import P.PointedCurveHeights.FamilyHeightBounds.InjFin
import P.PointedCurveHeights.FamilyHeightBounds.TopAlgebraicClosure
import P.PointedCurveHeights.FamilyHeightBounds.AlgebraMapAlgebraicClosureMap
import P.PointedCurveHeights.FamilyHeightBounds.OnePosNhds

namespace Arithmetic.SmoothCurve
namespace FamilyHeightBounds

theorem filterInProof_2 : BirationalData where
  restrictInProof_115 := isLocallyNoetherianLocallyOfFinite
  restrictInProof_125 := topologicalSpaceOpens
  restrictInProof_122 := hpHq
  restrictInProof_114 := flatEpiOfFlatOfSurjective
  restrictInProof_134 := subsingletonElimInProof_5
  restrictInProof_135 := algebraMapToAlgebra_7
  restrictInProof_127 := topSpecIdentity
  restrictInProof_112 := specAlgebraMap
  restrictInProof_123 := backPoint
  matrixInProof_386 := hfHg
  restrictInProof_139 := injInjective_6
  restrictInProof_142 := existsIsTranscendenceBasisSuperset_3
  restrictInProof_131 := injTranscendentalAlgebraMapIff
  restrictInProof_120 := injFin
  restrictInProof_105 := topAlgebraicClosure
  restrictInProof_107 := hyperfilterInProof_3
  restrictInProof_109 := chartCover
  restrictInProof_117 := moveFib
  restrictInProof_48 := algebraMapAlgebraicClosureMap
  restrictInProof_92 := filterUpwardsMemNhds
  restrictInProof_66 := memPresheaf
  restrictInProof_78 := opensIsAffineOpen
  restrictInProof_103 := onePosNhds
  restrictInProof_133 := opensIsAffineOpen_2
  restrictInProof_129 := maxLeMaxLeft_3
  restrictInProof_130 := finitePlaceRange
  restrictInProof_118 := gaugeInProof
  restrictInProof_96 := idealInProof_36
  restrictInProof_128 := existsEqAddOneHform
  restrictInProof_102 := existsEqAddOneOfNeZeroNe_4
  restrictInProof_108 := valuationBoundHcell
  restrictInProof_132 := existsNatGeHc

end FamilyHeightBounds

theorem filterTop_5 : FunctionFieldCondition_5 := FamilyHeightBounds.filterInProof_2.top (FamilyHeightBounds.locInProof_2 NodalFamilyLemmas.filterInProof_2 submoduleSubfield_10)

theorem filterInProof_29 : ArithmeticConditionCondition_12 := FamilyHeightBounds.pointsFactorial submoduleSubfield_10 NodalFamilyLemmas.filterInProof_2

theorem filterInProof_41 : FunctionFieldValuationBoundCondition_2 := FamilyHeightBounds.rootIff_10 submoduleSubfield_10 NodalFamilyLemmas.filterInProof_2

end Arithmetic.SmoothCurve
