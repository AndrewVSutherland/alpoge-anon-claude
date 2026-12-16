import P.TranscendenceValuations.ProjectiveLineMaps.MvPolynomial5
import P.TranscendenceValuations.ProjectiveLineMaps.PeriodPair
import P.TranscendenceValuations.ProjectiveLineMaps.MvPolynomialEvalDistinct
import P.TranscendenceValuations.ProjectiveLineMaps.MvPolynomial3
import P.TranscendenceValuations.ProjectiveLineMaps.ToFunMapAdd
import P.TranscendenceValuations.ProjectiveLineMaps.MvPolynomial4
import P.TranscendenceValuations.ProjectiveEndomorphisms.MvPolynomial
import P.TranscendenceValuations.ProjectiveLineMaps.FilterSignIdentity
import P.TranscendenceValuations.ProjectiveLineMaps.FitsMemProduct
import P.TranscendenceValuations.ProjectiveLineMaps.CardGt
import P.TranscendenceValuations.ProjectiveLineMaps.ValuePos
import P.TranscendenceValuations.ProjectiveLineMaps.ExpIdentity
import P.TranscendenceValuations.ProjectiveLineMaps.CardUnionLeSwap
import P.TranscendenceValuations.ProjectiveLineMaps.SmallInvMulLeIff
import P.TranscendenceValuations.ProjectiveLineMaps.MemSdiffReflTransGen
import P.TranscendenceValuations.ProjectiveLineMaps.CardFilterNormSqNonneg
import P.TranscendenceValuations.ProjectiveLineMaps.PosLogLogHeight
import P.TranscendenceValuations.ProjectiveLineMaps.FailQuot
import P.TranscendenceValuations.ProjectiveLineMaps.SubIff
import P.TranscendenceValuations.ProjectiveLineMaps.IntermediateFieldIndepConditionMap
import P.TranscendenceValuations.ProjectiveLineMaps.CenterInvariant2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics.mvPolynomialInProof_2

theorem binaryPolynomialSubIff : BinaryPolynomialSubIffPrimrecGtData where
  p1 := P.isInvertible
  p2 _ := P.binaryPolynomial_3
  p3Impl := P.subIff_36
  subIff_21 _ := P.mvPolynomialInProof_495
  finitePlace_12 := P.periodPair_18
  subIff_37 _ _ := P.periodPair_20
  primrecGt := P.mvPolynomialInProof_458
  baseInProof _ := P.mvPolynomialInProof_569
  powBoundInProof_23 := P.mvPolynomialInProof_549
  x1 := X.addValuationInProof
  x2Impl _ := X.lamInlInr_2
  powBoundInProof_2 := X.relHcard
  powBoundInProof_8 _ := X.mvPolynomialInProof_568
  valuePos_6 := valuePos_6
  finitePlace_4 := C.mvPolynomialInProof_489
  hMap_66 _ := C.mvPolynomialInProof_624
  hMap_129 _ := C.mvPolynomialInProof_487
  hMap_132 _ := C.mvPolynomialInProof_462
  c1 _ := C.finBasisUniv
  c2 _ _ _ := C.mvPolynomialInProof_355
  c3Impl _ _ := C.addGt_8
  ofNatCond := C.mvPolynomialInProof_142
  ofNatCond_2 _ _ _ _ := C.mvPolynomialInProof_291
  dvdRflAlg _ := C.mvPolynomialInProof_520
  dvdRflMk _ := C.mvPolynomialInProof_511
  htFinrankBound _ _ _ := C.mvPolynomialInProof_638
  valuePosOneNeZero _ _ := C.mvPolynomialEvalDistinct
  s1 := intermediateFieldBound
  s2 := valuationBound_18
  s3Impl := s3Impl
  s4Impl := s4Impl
  filterSignIdentity := filterSignIdentity
  cardGt := cardGt
  e1 := expIdentity_5
  e2 := e2
  e3Impl := e3Impl
  e4 := e4
  e5 := e5
  e6 := e6
  existsMaxImageEval := existsMaxImageEval
  relFilter := relFilter
  finitePlacePosIffMap := finitePlacePosIffMap
  posLogLogHeight := posLogLogHeight
  subIff_29 := subIff_29
  e8 := e8
  intermediateFieldIndepConditionMap := intermediateFieldIndepConditionMap
  algebraicNumbersRange_2 := algebraicNumbersRange_2
  key := centerInvariant

end ProjectiveLineDynamics.mvPolynomialInProof_2
