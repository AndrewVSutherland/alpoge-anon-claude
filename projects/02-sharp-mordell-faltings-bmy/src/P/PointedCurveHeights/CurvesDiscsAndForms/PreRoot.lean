import P.PointedCurveHeights.CurvesDiscsAndForms.HeightTransfer
import P.PointedCurveHeights.PointedCurveCells.ExistsMvPolynomialAeval
import P.PointedCurveHeights.CellHeightBounds.Filter
import P.PointedCurveHeights.RootDifferenceHeights.HeightOneSpectrumNatGenerator

namespace Arithmetic.MilnorWood.MarkedCurves
open GenusImpl GenusImpl.PointedCurveCells GenusImpl.CellHeightBounds

theorem coreInProof_3 (bGt : ModelCondition) (iooNeHasDerivAt : TopologicalSpaceMeromorphicAt) : DegreeMvPolynomialCondition :=
  have c := NormalForms.framePre
  have s := c.rootIff
  have atTopInProof_3 := mvPolynomialFIdentity hsCard_2
  have pre := arithmeticGenus_4 s hsCard_2 atTopInProof_3 (arithmeticGenus_3 hsCard_2)
  have aevalEqAlgebraMap := idealMvPolynomial_32 s pre
  have root := hWposCoeffCondition s hsCard_2
  ⟨bGt, iooNeHasDerivAt, CoversAndRothBounds.univIdentity_4, c, NormalForms.colIdentityMemBallSelf s, ringSeminormMapOne, hsCard_2, aevalEqAlgebraMap, root,
    idealMvPolynomial_31 s ringSeminormMapOne hsCard_2 pre (hzeroHcard coeffConditionMatrix) hcellHrest,
    atTopHrange s ringSeminormMapOne hsCard_2 atTopInProof_3 aevalEqAlgebraMap (rootIffStrictValuation c atTopInProof_3),
    cellsHrange c ringSeminormMapOne hsCard_2 aevalEqAlgebraMap root (hCGenus s hsCard_2),
    isIntegralNeZeroMap c hcoefComap (rootIffSubtypeMembership c), charZeroRingHom c, hwMemSingletonIff,
    bGtTopIdentity bGt iooNeHasDerivAt⟩

end Arithmetic.MilnorWood.MarkedCurves
