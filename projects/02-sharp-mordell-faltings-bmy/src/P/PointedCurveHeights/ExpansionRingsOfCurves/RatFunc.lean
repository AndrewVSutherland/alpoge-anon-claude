import P.PointedCurveHeights.CurvesAndFunctionFields.SzpiroCount
import P.PointedCurveHeights.FunctionFieldModels.FilterGenus
import P.PointedCurveHeights.ExpansionRingsOfCurves.Submodule
import P.PointedCurveHeights.ExpansionRingsOfCurves.StatementEqProofType
import P.PointedCurveHeights.ExpansionRingsOfCurves.LeadingCoeffEq
import P.PointedCurveHeights.ExpansionRingsOfCurves.HsurjIsLocalRing
import P.PointedCurveHeights.ExpansionRingsOfCurves.BeforeHahnSeries
import P.PointedCurveHeights.ExpansionRingsOfCurves.ToSubringMem
import P.PointedCurveHeights.ExpansionRingsOfCurves.IsSeparatedSpec
import P.PointedCurveHeights.ExpansionRingsOfCurves.Proved
import P.PointedCurveHeights.ExpansionRingsOfCurves.Chart
import P.PointedCurveHeights.ExpansionRingsOfCurves.WordsField
import P.PointedCurveHeights.ExpansionRingsOfCurves.QuotientKerEquivOfSurjectiveEqMaximalIdeal
import P.PointedCurveHeights.ExpansionRingsOfCurves.MapZero
import P.PointedCurveHeights.ExpansionRingsOfCurves.AdjoinIdentityOrder
import P.PointedCurveHeights.ExpansionRingsOfCurves.HftopHahnSeries
import P.PointedCurveHeights.ExpansionRingsOfCurves.Shift
import P.PointedCurveHeights.ExpansionRingsOfCurves.RatFunc2
import P.PointedCurveHeights.ExpansionRingsOfCurves.TailGt
import P.PointedCurveHeights.ExpansionRingsOfCurves.FunctionField
import P.PointedCurveHeights.ExpansionRingsOfCurves.AdjoinRoot
import P.PointedCurveHeights.ExpansionRingsOfCurves.WordsOrder
import P.PointedCurveHeights.ExpansionRingsOfCurves.PerfectFieldOfCharZero
import P.PointedCurveHeights.ExpansionRingsOfCurves.HcomapEqHdiscTransfer
import P.PointedCurveHeights.ExpansionRingsOfCurves.WordsSubalgebra
import P.PointedCurveHeights.ExpansionRingsOfCurves.MvPolynomialIdentity
import P.PointedCurveHeights.ExpansionRingsOfCurves.EvalEqZero
import P.PointedCurveHeights.ExpansionRingsOfCurves.FinrankIffProjectiveVarieties
import P.PointedCurveHeights.ExpansionRingsOfCurves.SectionsOpensSmall
import P.PointedCurveHeights.ExpansionRingsOfCurves.Ideal
import P.PointedCurveHeights.ExpansionRingsOfCurves.LamMemInsertOfMem
import P.PointedCurveHeights.ExpansionRingsOfCurves.IsDiscreteValuationRingExists
import P.PointedCurveHeights.ExpansionRingsOfCurves.InclLocalSubring
import P.PointedCurveHeights.ExpansionRingsOfCurves.WordsField2
import P.PointedCurveHeights.ExpansionRingsOfCurves.InjNeIffMapToW
import P.PointedCurveHeights.ExpansionRingsOfCurves.ValuationBoundMatrix

namespace Arithmetic.SmoothCurve

theorem mapZeroBeforeSingle : QuotMonotoneConditionGradientData where
  dimensionInProof_90 := haveIPrimeOrder
  dimensionInProof_130 := adjoinIdentityOrder
  dimensionInProof_177 := redAlgebraMap_2
  dimensionInProof_162 := mapZero_3
  dimensionInProof_127 := hsHc
  dimensionInProof_173 := toSubringMem
  dimensionInProof_128 := atlasCover_2
  dimensionInProof_146 := atPrime
  dimensionInProof_113 := isDiscreteValuationRingExists_3
  dimensionInProof_155 := lamMemInsertOfMem
  dimensionInProof_137 := hsurjIsLocalRing
  dimensionInProof_154 := inclInProof
  dimensionInProof_176 := perfectFieldOfCharZero
  dimensionInProof_163 := leadingCoeffEq
  dimensionInProof_172 := beforeSingle
  dimensionInProof_117 := hcomapEqHdisc
  dimensionInProof_153 := adjoinRoot_10
  dimensionInProof_145 := rootArithmetic_9
  dimensionInProof_170 := hlocMonOrder
  dimensionInProof_111 := comapDistinct_4
  arithmeticCondition_35 := injNeIffMap
  dimensionInProof_159 := functionFieldCommRingCatIsoToRing
  dimensionInProof_169 := sectionsOpens
  dimensionInProof_175 := provedInProof_2
  dimensionInProof_151 := specIdentityRange
  dimensionInProof_114 := isSeparatedSpec
  dimensionInProof_140 := valuationBoundMatrix
  dimensionInProof_149 := wordsField_3
  dimensionInProof_110 := wordsField_2
  dimensionInProof_133 := wordsOrder
  dimensionInProof_156 := wordsField
  dimensionInProof_167 := wordsKey
  dimensionInProof_141 := wordsSubalgebra
  dimensionInProof_171 := filterTopFilter_2

theorem topFilter_3 : TopFilterValuesRatFuncDimensionData := mapZeroBeforeSingle.top (filterInProof_2.before filterGenus)

theorem topFilter_2 : PerfectFieldPairCondition_2 := topFilter_3.topFilter_2

theorem topFilter_5 : PerfectFieldSmoothCurveCondition_4 := topFilter_3.topFilter_5

theorem finrankEqLogHeight : IterateClass := topFilter_3.values

theorem topFilter : PerfectFieldPairCondition := topFilter_3.topFilter

theorem topFilter_4 : NumberFieldPairCondition_11 := topFilter_3.topFilter_4

theorem ratFunc_32 : NumberFieldFinrankCondition_77 := topFilter_3.ratFunc_32

end Arithmetic.SmoothCurve
