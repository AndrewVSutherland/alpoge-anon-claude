import P.PointedCurveHeights.PointedCurveNormalForms.CoeffConditionHC
import P.PointedCurveHeights.PointedCurveNormalForms.HIspanResidue
import P.PointedCurveHeights.PointedCurveNormalForms.ArithmeticGenus3
import P.PointedCurveHeights.PointedCurveNormalForms.BijectiveToRingHom
import P.PointedCurveHeights.PointedCurveNormalForms.MeasureRem
import P.PointedCurveHeights.PointedCurveNormalForms.IsAdmissibleIdeal
import P.PointedCurveHeights.PointedCurveNormalForms.ColIdentityMemBallSelf
import P.PointedCurveHeights.PointedCurveNormalForms.HboundUnits
import P.PointedCurveHeights.PointedCurveNormalForms.HunitIsUnit
import P.PointedCurveHeights.PointedCurveNormalForms.HIspanHcoverAdm
import P.PointedCurveHeights.PointedCurveNormalForms.OrderOrderNonpos
import P.PointedCurveHeights.PointedCurveNormalForms.ArithmeticGenus2
import P.PointedCurveHeights.PointedCurveNormalForms.Generate
import P.PointedCurveHeights.PointedCurveNormalForms.RootIffPolynomialIdentity
import P.PointedCurveHeights.PointedCurveNormalForms.ArithmeticGenus
import P.PointedCurveHeights.PointedCurveNormalForms.HnormPull
import P.PointedCurveHeights.PointedCurveNormalForms.ResidueFieldHC
import P.PointedCurveHeights.PointedCurveNormalForms.NthHahnSeries
import P.PointedCurveHeights.PointedCurveNormalForms.RootIsUnit
import P.PointedCurveHeights.PointedCurveNormalForms.IsChainNil
import P.PointedCurveHeights.PointedCurveNormalForms.HdiscGenus
import P.PointedCurveHeights.PointedCurveNormalForms.RootIffNormalForm
import P.PointedCurveHeights.PointedCurveNormalForms.HahnSeriesCoeffTruncLTOfLt
import P.PointedCurveHeights.PointedCurveNormalForms.PowerSeriesCoeff
import P.PointedCurveHeights.PointedCurveNormalForms.HFFIdentity
import P.PointedCurveHeights.PointedCurveNormalForms.GenusCardCondition
import P.PointedCurveHeights.PointedCurveNormalForms.LetIAlgebraMapMap
import P.PointedCurveHeights.PointedCurveNormalForms.HDSmoothHypersurfacesMap
import P.PointedCurveHeights.PointedCurveNormalForms.SmoothHypersurfacesEffectiveForm
import P.PointedCurveHeights.PointedCurveNormalForms.IsAdmissibleGenus
import P.PointedCurveHeights.PointedCurveNormalForms.IsUnitHC

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

theorem filterInProof_2 : BirationalData where
  extensionsInProof_5 := bijectiveToRingHom
  genusInProof_2 := measureRem
  root := hDSmoothHypersurfacesMap
  genusInProof := coeffConditionHC
  move := hCInProof_3
  extensionsInProof := orderOrderNonpos
  relation := hFFIdentity
  pair := pairInProof_10
  extensionsInProof_11 := powerSeriesCoeff_6
  generate := generateInProof
  extensionsInProof_7 := arithmeticGenus_7
  extensionsInProof_2 := isUnitHC
  extensionsInProof_8 := genusCardCondition
  polynomialIdentity_7 := rootIsUnit
  normLePadicAlgCl := letIAlgebraMapMap
  normalForm := isChainNil
  genusInProof_3 := arithmeticGenus_5
  mulEqMapMatrix := rootIffPolynomialIdentity
  framesInProof_3 := hnormPull
  extensionsInProof_6 := isAdmissibleGenus
  extensions := arithmeticGenus_6
  model := residueFieldHC
  existsDominatesLocalRing := hIspanHcoverAdm
  differentiableOnIdentity_2 := colIdentityMemBallSelf
  powMemO := hIspanResidue
  constantInProof := hdiscGenus
  strictValuation := smoothHypersurfacesEffectiveForm_4
  extensionsInProof_3 := isAdmissibleIdeal
  extensionsInProof_9 := hunitIsUnit_3
  extensionsInProof_4 := rootIffNormalForm
  extensionsInProof_10 := hboundUnits

theorem framePre : TopIntSmulSubData := filterInProof_2.top

end Arithmetic.MilnorWood.GenusImpl.NormalForms
