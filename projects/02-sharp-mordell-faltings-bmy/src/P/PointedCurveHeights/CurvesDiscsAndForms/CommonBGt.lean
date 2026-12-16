import P.MilnorWoodMethod.GoodReductionHeights.SubmoduleChart
import P.PointedCurveHeights.CurvesDiscsAndForms.BGtDetIdentity
import P.PointedCurveHeights.CurvesDiscsAndForms.BGtAdjoint
import P.PointedCurveHeights.CurvesDiscsAndForms.HglueHzero
import P.PointedCurveHeights.CurvesDiscsAndForms.FormHeightCharZero

namespace Arithmetic.MilnorWood
open CoversAndRothBounds TupleHeightInequality

theorem commonBGt : BasisDerivationCondition :=
  have h := isAlgebraicAdjoin
  have aevalEqPolynomial := charZeroCharZeroOfInjectiveAlgebra_6
  have common := bGtHconn bGt
  have cardBound := hrangeHdisc h.openPartialHomeomorphEqTarget qualitativeNaturalAbc
  have proj := bGtFderivCondition bGt common
  have baseIdealMembership := connectedSpaceInProof memClosureIffNhdsNotNonemptyIffEq common preMvPolynomial
    (hSpaceHchart (elimSubsetAdjoin aevalEqPolynomial) preMvPolynomial) keyOpenPartialHomeomorph mvPolynomialAlgebraMap_4 proj
  formHeightCharZero aevalEqPolynomial (opensAlgebraicGeometry h.spanBound_3 aevalEqPolynomial (logCondition_8 h.logInProof_20) powIffMemABound
      (finiteTypeSubalgebra powIffMemABound) idealSpan_15) (boundOneLeAbs aevalEqPolynomial powIffMemABound hcDerivationIdentity) containsSpecialLinear_3
    matrixCondition_40 (bGt_3 bGt h.cover qualitativeNaturalAbc cardBound (mvPolynomialAeval_17 qualitativeNaturalAbc cardBound)
      (hrangeSubalgebra h.bounded qualitativeNaturalAbc) (pointsHrange h.rankLePow h.toSubringLocalRing qualitativeNaturalAbc))
    proj baseIdealMembership inlIdentityExpBound (hglueHzero_2 bGt (bGtMod bGt) baseIdealMembership inlIdentityExpBound)
    (bGtAdjoint bGt (bGtDetIdentity bGt filterTopBGt common)) (bGtLoc bGt filterTopBGt) positivity

end Arithmetic.MilnorWood
