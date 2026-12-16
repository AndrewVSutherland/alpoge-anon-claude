import P.ShafarevichVarieties.AffinePatches.RangeUnionMap
import P.ShafarevichVarieties.DerivationsAtValuations.ProjectiveVarietiesMap
import P.ShafarevichVarieties.DerivationsAtValuations.ProjectiveVarietiesMap2
import P.ShafarevichVarieties.DerivationsAtValuations.SubringChartMap
import P.ShafarevichVarieties.DerivationsAtValuations.FormsSatMap
import P.ShafarevichVarieties.AffinePatches.InjNeIffMap
import P.ShafarevichVarieties.DerivationsAtValuations.CanConsMap
import P.ShafarevichVarieties.DerivationsAtValuations.CanResidueMap
import P.ShafarevichVarieties.DerivationsAtValuations.SubmoduleCanMap
import P.ShafarevichVarieties.AffinePatches.OfMapIsHomogeneous
import P.ShafarevichVarieties.AffinePatches.PassKill
import P.ShafarevichVarieties.AffinePatches.SubringGenEvalCanData
import P.ShafarevichVarieties.DerivationsAtValuations.ProjectiveVarietiesMap3
import P.ShafarevichVarieties.DerivationsAtValuations.ProjectiveVarieties2
import P.ShafarevichVarieties.DerivationsAtValuations.ProjectiveVarieties
import P.ShafarevichVarieties.DerivationsAtValuations.DualRegMap
import P.ShafarevichVarieties.DerivationsAtValuations.NullAevalMap
import P.ShafarevichVarieties.AffinePatches.ValuationBoundCharZeroMap
import P.ShafarevichVarieties.ComputableHeightBounds.NiceSat
import P.ShafarevichVarieties.DerivationsAtValuations.ValuationIdentitySatMap
import P.ShafarevichVarieties.DerivationsAtValuations.IntegralAlgebraicClosureMap
import P.ShafarevichVarieties.AffinePatches.CanFrame
import P.ShafarevichVarieties.AffinePatches.ProjectiveVarieties
import P.ShafarevichVarieties.AffinePatches.ProjectiveVarieties2
import P.ShafarevichVarieties.AffinePatches.ProjectiveVarieties5
import P.ShafarevichVarieties.AffinePatches.Integral
import P.ShafarevichVarieties.EffectiveVarietyCounts.IsHomogeneousXPowEmpty
import P.ShafarevichVarieties.DerivationsAtValuations.LetIAlgebraMapMap
import P.ShafarevichVarieties.DerivationsAtValuations.NeZeroIntermediateFieldMap
import P.ShafarevichVarieties.AffinePatches.ToAlgebraAlgebraMapMap
import P.ShafarevichVarieties.AffinePatches.DistIdentityMinpolyIdentityMap
import P.ShafarevichVarieties.DerivationsAtValuations.AllSuccPosMap
import P.ShafarevichVarieties.AffinePatches.AlgebraicNumbersColIdentityMap
import P.ShafarevichVarieties.DerivationsAtValuations.HDSmoothHypersurfacesMap
import P.ShafarevichVarieties.AffinePatches.FrameFgTopIff
import P.ShafarevichVarieties.DerivationsAtValuations.ProjectiveVarieties3
import P.ShafarevichVarieties.AffinePatches.Den
import P.ShafarevichVarieties.DerivationsAtValuations.FiniteTypeSubalgebraMap
import P.ShafarevichVarieties.AffinePatches.CoeffMapFinsuppMembershipMap
import P.ShafarevichVarieties.DerivationsAtValuations.StarIdentityArchMap
import P.ShafarevichVarieties.AlternantForms.LeInclusion
import P.ShafarevichVarieties.DerivationsAtValuations.FixedDegree
import P.ShafarevichVarieties.DerivationsAtValuations.BoundedDegree
import P.ShafarevichVarieties.AffinePatches.ProjectiveVarieties3
import P.ShafarevichVarieties.DerivationsAtValuations.StarIdentityPderivGtMap
import P.ShafarevichVarieties.AffinePatches.NeZeroMulPosMap
import P.ShafarevichVarieties.AffinePatches.StarIdentitySumNonnegMap
import P.ShafarevichVarieties.AffinePatches.ProjectiveVarieties4
import P.ShafarevichVarieties.AffinePatches.PatchRes
import P.ShafarevichVarieties.AffinePatches.NiceCan
import P.ShafarevichVarieties.DerivationsAtValuations.Coord
import P.ShafarevichVarieties.DerivationsAtValuations.CharZeroRingHomMap
import P.ShafarevichVarieties.DerivationsAtValuations.DerivationCondition
import P.ShafarevichVarieties.AffinePatches.RingsUnion
import P.ShafarevichVarieties.AffinePatches.Push
import P.ShafarevichVarieties.DerivationsAtValuations.CharZeroCharZeroOfInjectiveAlgebra
import P.ShafarevichVarieties.AffinePatches.AlgebraicIndependentDerivation
import P.ShafarevichVarieties.DerivationsAtValuations.FinAlgebraicIndependentEmptyTypeMap
import P.ShafarevichVarieties.AffinePatches.HfMemUnionLeft
import P.ShafarevichVarieties.DerivationsAtValuations.AevalMapProdMap
import P.ShafarevichVarieties.AffinePatches.AevalOneLeMap
import P.ShafarevichVarieties.DerivationsAtValuations.Ext
import P.ShafarevichVarieties.DerivationsAtValuations.SatMoveMap
import P.ShafarevichVarieties.AffinePatches.FinrankValuationSubringMap
import P.ShafarevichVarieties.DerivationsAtValuations.LogBoundHFMap
import P.ShafarevichVarieties.DerivationsAtValuations.MulLeMulOfNonnegLeftMap
import P.ShafarevichVarieties.DerivationsAtValuations.StarIdentityZeroLeMap
import P.ShafarevichVarieties.DerivationsAtValuations.AevalSmoothHypersurfacesMap
import P.ShafarevichVarieties.DerivationsAtValuations.AevalHGGIndepMap
import P.ShafarevichVarieties.DerivationsAtValuations.SzHF

namespace ProjectiveVarieties

theorem valuationSubringMatrixCondition : RingsPatchesGlobalData where
  rings := rangeUnionMap
  hMap_40 := projectiveVarietiesMap_14
  qMemAlgebraMap := projectiveVarietiesMap_2
  hMap_38 := subringChartMap
  hMap_76 := formsSatMap
  evalEqZero_6 := injNeIffMap
  aevalIdentityWittVector := canConsMap
  hMap_18 := canResidueMap
  patches := submoduleCanMap_2
  hMap_251 := mvPolynomialClearMap
  hMap_184 := charZeroAlgebraMapMap_2
  hMap_170 := valuationBoundCanMap
  maximalIdealEqLog := projectiveVarietiesMap
  pairwiseEqInjOn := projectiveVarieties_7
  null := projectiveVarieties_23
  hMap_121 := dualRegMap
  hMap_58 := nullAevalMap
  hMap_186 := valuationBoundCharZeroMap
  irred := irredInProof_6
  injectiveMvPolynomial := valuationIdentitySatMap
  hMap_187 := integralAlgebraicClosureMap
  effectiveInProof_8 := submoduleCanMap
  projectiveVarieties_4 := projectiveVarieties_42
  projectiveVarieties_5 := projectiveVarieties_19
  differentiableAtGtTop := projectiveVarieties_28
  integral := integralInProof_28
  integralInProof_31 := integralInProof_24
  normLePadicAlgCl := letIAlgebraMapMap
  toAddEquivInProof := neZeroIntermediateFieldMap
  hMap_225 := toAlgebraAlgebraMapMap
  mvPolynomialInProof_395 := distIdentityMinpolyIdentityMap
  polynomialIdentityFactorial := allSuccPosMap
  product := algebraicNumbersColIdentityMap
  root := hDSmoothHypersurfacesMap
  mvPolynomialInProof_4 := irredIntegral
  hMap_50 := projectiveVarieties_22
  hMap_31 := replaceCharZeroMap
  hMap_92 := finiteTypeSubalgebraMap
  logInProof_28 := coeffMapFinsuppMembershipMap
  hMap_193 := starIdentityArchMap
  hMap_70 := finRangeMap
  connected := fixedDegree
  bounded := boundedDegree_27
  isLocallyConstantInProof_2 := projectiveVarieties_21
  line := starIdentityPderivGtMap
  derivationCondition_9 := neZeroMulPosMap
  matrixCondition_26 := starIdentitySumNonnegMap
  birationalInProof_38 := projectiveVarieties_18
  derivationCondition_5 := resRingHomMap
  boundedDegree_78 := boundedDegree_70
  derivationCondition_8 := derivationCondition_15
  polynomialMvPolynomial_8 := charZeroRingHomMap
  derivationCondition_3 := derivationCondition_14
  matrixAevalSubalgebra := starIdentityIdealMap
  hMap_161 := distIdentityGenMap
  hMap_71 := charZeroCharZeroOfInjectiveAlgebra_17
  hMap_217 := morGtFinMap
  projectiveVarieties_14 := finAlgebraicIndependentEmptyTypeMap
  germCoeff := frameUnivMap
  present := aevalMapProdMap
  hMap_211 := aevalOneLeMap
  hMap_169 := projectiveVarietiesMap_6
  preImp := satMoveMap_2
  hMap_226 := finrankValuationSubringMap
  polynomialMvPolynomial_2 := logBoundHFMap
  hMap_252 := mulLeMulOfNonnegLeftMap
  hMap_185 := starIdentityZeroLeMap
  hMap_208 := aevalSmoothHypersurfacesMap
  reduce := aevalHGGIndepMap
  rationalPoint_5 := aevalStabLt

end ProjectiveVarieties
