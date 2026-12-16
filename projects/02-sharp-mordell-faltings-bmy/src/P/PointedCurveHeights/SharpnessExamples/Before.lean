import P.PointedCurveHeights.SharpnessExamples.ArithmeticConditionCondition
import P.PointedCurveHeights.SharpnessExamples.ExistsEvalReflectPos
import P.PointedCurveHeights.SharpnessExamples.ProjectiveVarieties
import P.PointedCurveHeights.SharpnessExamples.ElimCondition
import P.PointedCurveHeights.SharpnessExamples.ColIdentityMemBallSelf
import P.PointedCurveHeights.SharpnessExamples.SmoothHypersurfacesMap
import P.PointedCurveHeights.SharpnessExamples.FixAevalIdentity
import P.PointedCurveHeights.SharpnessExamples.Nonnegative
import P.PointedCurveHeights.SharpnessExamples.Arithmetic
import P.PointedCurveHeights.SharpnessExamples.MulHeightDen
import P.PointedCurveHeights.SharpnessExamples.FinsuppMembershipTIdentity
import P.PointedCurveHeights.SharpnessExamples.AlgebraicClosureRatFunc
import P.PointedCurveHeights.SharpnessExamples.Bound
import P.PointedCurveHeights.SharpnessExamples.HRCastNeZero
import P.PointedCurveHeights.SharpnessExamples.RevIdealMembership
import P.PointedCurveHeights.SharpnessExamples.ValuationSubring
import P.PointedCurveHeights.SharpnessExamples.Derivation2
import P.PointedCurveHeights.SharpnessExamples.LaurentSeriesDerivative
import P.PointedCurveHeights.SharpnessExamples.MvPolynomialEqAeval
import P.PointedCurveHeights.SharpnessExamples.IteratedPreimage
import P.PointedCurveHeights.SharpnessExamples.SubfieldClosure
import P.PointedCurveHeights.SharpnessExamples.AevalMemAdjoinSimpleSelf
import P.PointedCurveHeights.SharpnessExamples.RevRes
import P.PointedCurveHeights.SharpnessExamples.Shift
import P.PointedCurveHeights.SharpnessExamples.CastNeZeroMulSupport
import P.PointedCurveHeights.SharpnessExamples.DiscrHeight
import P.PointedCurveHeights.SharpnessExamples.DenNzHxdef
import P.PointedCurveHeights.SharpnessExamples.ToAlgebraSubgroupMap
import P.PointedCurveHeights.SharpnessExamples.AdjoinRootCoeffsNonemptyIff
import P.PointedCurveHeights.SharpnessExamples.HpdegSubfield
import P.PointedCurveHeights.SharpnessExamples.ReflectReverse
import P.PointedCurveHeights.SharpnessExamples.MonicXPowSubCNe

namespace Arithmetic.MilnorWood.SharpnessExamples

theorem elimInProof_3 : NumberFieldInjectiveCondition ∧ ArithmeticCondition_229 :=
  computableCurves coreInProof_3 algebraicClosureRatFunc_2 aevalToRingHom_2 powerSeriesCoeffZeroEq reflectReverse ptsRev adjoinRoot_4
    laurentSeriesDerivative toAlgebraSubgroupMap hpdegSubfield revRes projectiveVarieties_7 natDegreeInProof_4 nullAevalMap
    hRCastNeZero castNeZeroMulSupport detIdentityPts subfieldClosure_5 finsuppMembershipTIdentity colIdentityMemBallSelf revIdealMembership_2
    eNNRealOfReal_4 htInProof discrHeight revIdealMembership elimCondition_11 discrDivisibilityTotalWeight monicXPowSubCNe
    smoothHypersurfacesMap denNzHxdef fixAevalIdentity

theorem before : IndependentGeneratorDimensionData where
  toDegreeMvPolynomialCondition := coreInProof_3
  slope := cardEqGenus.1
  orderInProof_3 := cardEqGenus.2
  orderInProof_4 := algebraicClosureRatFunc_2
  normal := aevalToRingHom_2
  evalCondition := powerSeriesCoeffZeroEq aevalToRingHom_2
  reverse := reflectReverse
  orderInProof_15 := ptsRev coreInProof_3 aevalToRingHom_2 (powerSeriesCoeffZeroEq aevalToRingHom_2) reflectReverse
  leibniz := laurentSeriesDerivative
  radical := toAlgebraSubgroupMap
  orderInProof_17 := hpdegSubfield
  pairwiseEqInjOn := projectiveVarieties_7
  orderInProof_9 := hRCastNeZero
  heightOneSpectrum_13 := castNeZeroMulSupport
  orderInProof_2 := finsuppMembershipTIdentity
  orderInProof_7 := revIdealMembership_2 reflectReverse toAlgebraSubgroupMap hpdegSubfield subfieldClosure_5 finsuppMembershipTIdentity colIdentityMemBallSelf
  orderInProof_11 := eNNRealOfReal_4
  orderInProof_19 := htInProof
  orderInProof_14 := discrDivisibilityTotalWeight
  subfieldsInProof := monicXPowSubCNe
  polynomialInProof_24 := denNzHxdef

end Arithmetic.MilnorWood.SharpnessExamples
