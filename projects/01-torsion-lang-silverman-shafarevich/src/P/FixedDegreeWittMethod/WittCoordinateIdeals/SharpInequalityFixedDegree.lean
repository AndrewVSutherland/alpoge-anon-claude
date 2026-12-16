import P.FixedDegreeWittMethod.WittCoordinateIdeals.BirationalData
import P.FixedDegreeWittMethod.WittCoordinateIdeals.TruncateDen
import P.FixedDegreeWittMethod.CharacteristicPElimination.SpecIdentityLen
import P.FixedDegreeWittMethod.WittCoordinateIdeals.HcalcRelativeForm
import P.NumberFieldAbc.DenominatorBounds.BGtCancel
import P.EffectiveVojtaInequality.DegreeOneTransfer.LenDen
import P.NumberFieldAbc.DenominatorBounds.LogDenominator
import P.FixedDegreeWittMethod.WittCoordinateIdeals.HTsubCUniformPoints
import P.FixedDegreeWittMethod.WittCoordinateIdeals.MvPolynomial
import P.FixedDegreeWittMethod.WittCoordinateIdeals.CenterInvariantZeroApply
import P.FixedDegreeWittMethod.WittCoordinateIdeals.HmonoCoeff
import P.FixedDegreeWittMethod.WittCoordinateIdeals.EquivFinKey
import P.FixedDegreeWittMethod.WittCoordinateIdeals.HxFilter2
import P.FixedDegreeWittMethod.WittVectorFiltrations.SpanInverse
import P.FixedDegreeWittMethod.WittCoordinateIdeals.SpanLin
import P.FixedDegreeWittMethod.WittCoordinateIdeals.DiagonalMonomialHsuppKey
import P.FixedDegreeWittMethod.WittCoordinateIdeals.SpanBGt
import P.NumberFieldHouses.FixedDegreeWittVectors.LenHlastPrimeCondition
import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionHcardKey
import P.FixedDegreeWittMethod.WittCoordinateIdeals.FinrankFinrankPos
import P.EffectiveHeightBounds.SuccessiveMinima.SubmoduleValuePos
import P.FixedDegreeWittMethod.WittCoordinateIdeals.InstDirectSumDecomposition
import P.FixedDegreeWittMethod.InfinitePlaceShapes.HcardAevalElimEval
import P.FixedDegreeWittMethod.WittCoordinateIdeals.Factorial
import P.FixedDegreeWittMethod.WittCoordinateIdeals.HsizePowBound
import P.FixedDegreeWittMethod.WittCoordinateIdeals.DualContractionCoordinateCompare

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
