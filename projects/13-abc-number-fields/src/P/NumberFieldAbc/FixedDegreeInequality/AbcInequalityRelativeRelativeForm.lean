import P.NumberFieldAbc.RelativeForm.BirationalData
import P.NumberFieldAbc.CharPElimination.TruncateDen
import P.FixedDegreeWittMethod.WittCoordinateIdeals.HcalcRelativeForm
import P.NumberFieldAbc.DenominatorBounds.BGtCancel
import P.NumberFieldAbc.DenominatorBounds.LogDenominator
import P.NumberFieldAbc.FixedDegreeInequality.EquivFinKey
import P.NumberFieldAbc.FixedDegreeInequality.HfinCompHspanMap
import P.NumberFieldAbc.FixedDegreeInequality.HmonoCoeff
import P.NumberFieldAbc.FixedDegreeInequality.HxFilter2
import P.NumberFieldAbc.FixedDegreeInequality.CastGtHsize
import P.NumberFieldAbc.FixedDegreeInequality.SpanLin
import P.NumberFieldAbc.FixedDegreeInequality.DiagonalMonomialHsuppKey
import P.NumberFieldAbc.FixedDegreeInequality.EmptyElimEmpty
import P.NumberFieldAbc.FixedDegreeInequality.ExistsIsIntegralFunctionField
import P.NumberFieldAbc.UniformEffectiveAlgebra.CardConditionHcardKey
import P.NumberFieldAbc.FixedDegreeInequality.FinrankFinrankPos
import P.NumberFieldAbc.FixedDegreeInequality.SubmoduleValuePos
import P.NumberFieldAbc.FixedDegreeInequality.MvPolynomial
import P.NumberFieldAbc.FixedDegreeInequality.LogarithmicRadicalLog
import P.NumberFieldAbc.FixedDegreeInequality.HnextHdown
import P.NumberFieldAbc.FixedDegreeInequality.DualContractionCoordinateCompare

namespace Arithmetic.FixedDegree

theorem filterInProof_2 : BirationalData where
  specIdentity := truncateInProof_2
  algebra := specIdentityLen
  wide := hcalcRelativeForm
  univInProof := bGtCancel_2
  input := lenDen
  chain := logDenominator
  primeCharP_3 := hTsubCUniformPoints
  mvPolynomialInProof_50 := mvPolynomialInProof_50
  linear := centerInvariantZeroApply
  inverse := hmonoCoeff
  normLePow := equivFinKey
  existsMvPolynomialAeval_3 := hxFilter_2
  normal := spanInverse
  chartImpl := spanLin
  polyInProof_3 := diagonalMonomialHsuppKey
  midCells := spanBGt
  lLeSubring := lenHlastPrimeCondition
  plain := cardConditionHcardKey
  kinds := finrankFinrankPos_12
  leafInProof := submoduleValuePos
  decomposition := instDirectSumDecomposition
  cardBound_3 := hcardAevalElimEval
  small := factorialInProof_99
  step := hsizePowBound
  algebraicIndependentGtIdeal := dualContractionCoordinateCompare

theorem leafClearFilter : NumberFieldRelativeInequalityAt_4 := leafClear filterInProof_2

theorem relativeForm : AbcRelativeFixedDegree := abcRelativeFixedDegree filterInProof_2

theorem sharpInequalityFixedDegree : SharpInequalityFixedDegree := sharpInequalityFixedDegree_2 relativeForm

end Arithmetic.FixedDegree
