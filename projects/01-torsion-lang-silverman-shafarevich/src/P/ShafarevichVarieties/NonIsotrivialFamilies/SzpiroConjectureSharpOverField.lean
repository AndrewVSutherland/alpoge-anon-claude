import P.ShafarevichVarieties.NonIsotrivialFamilies.Szpiro
import P.ShafarevichVarieties.ModuliHyperbolicity.SmoothHypersurfacesHyperbolic
import P.ShafarevichVarieties.GoodReductionOfForms.MvPolynomialMonomial
import P.ShafarevichVarieties.GoodReductionOfForms.SubmoduleMatrixAckMembership
import P.ShafarevichVarieties.GoodReductionOfForms.MvPolynomialSubtypeMap
import P.ShafarevichVarieties.GoodReductionOfForms.SmoothHypersurfaces2
import P.ShafarevichVarieties.GoodReductionOfForms.SmoothHypersurfaces
import P.ShafarevichVarieties.GoodReductionOfForms.TransitionMap
import P.ShafarevichVarieties.GoodReductionOfForms.Lift
import P.ShafarevichVarieties.AlternantForms.MvPolynomial
import P.ShafarevichVarieties.AlternantForms.Solve
import P.ShafarevichVarieties.GoodReductionOfForms.AlgebraicClosureGeneralLinearGroup
import P.ShafarevichVarieties.GoodReductionOfForms.FieldIdentityValuationSubringMap
import P.ShafarevichVarieties.GoodReductionOfForms.DescPairIdentityMap
import P.ShafarevichVarieties.SmallHeightTwists.TopSmoothHypersurfaces
import P.ShafarevichVarieties.SmallHeightTwists.TopMvPolynomialMap
import P.ShafarevichVarieties.SmallHeightTwists.GeneralLinearGroupAlgebraicClosure
import P.ShafarevichVarieties.NonIsotrivialFamilies.KillHD
import P.ShafarevichVarieties.NonIsotrivialFamilies.SmoothHypersurfaces2
import P.ShafarevichVarieties.SmallHeightTwists.ValuationIdentityNumberFieldMap
import P.ShafarevichVarieties.NonIsotrivialFamilies.AlgebraicClosureInd
import P.ShafarevichVarieties.SmallHeightTwists.Fin3
import P.ShafarevichVarieties.SmallHeightTwists.IndTransNe
import P.ShafarevichVarieties.SmallHeightTwists.FieldMvPolynomialMap
import P.ShafarevichVarieties.NonIsotrivialFamilies.ConstantZeroAll
import P.ShafarevichVarieties.NonIsotrivialFamilies.NonnegIffMatrix
import P.ShafarevichVarieties.NonIsotrivialFamilies.IndCoeffIdentityMap
import P.ShafarevichVarieties.NonIsotrivialFamilies.ProjectiveVarieties
import P.ShafarevichVarieties.NonIsotrivialFamilies.SmoothHypersurfaces
import P.ShafarevichVarieties.NonIsotrivialFamilies.HGHasDerivAt
import P.ShafarevichVarieties.NonIsotrivialFamilies.RangeCoeffMap
import P.ShafarevichVarieties.NonIsotrivialFamilies.IndCharZeroMap
import P.ShafarevichVarieties.NonIsotrivialFamilies.UnionValuation
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.AwayLocalization
import P.ShafarevichVarieties.ReductionOfIdeals.Int
import P.ShafarevichVarieties.ComputableHeightBounds.MemRangeSuccIffCastMul
import P.ShafarevichVarieties.SmallHeightTwists.SmoothHypersurfaces3
import P.ShafarevichVarieties.SmallHeightTwists.ImpMapMulMap
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.ScalarColumnImage
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.SmoothHypersurfaces
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.AckMembershipStarIdentityMap
import P.ShafarevichVarieties.SmallHeightTwists.SmoothHypersurfaces2
import P.ShafarevichVarieties.SmallHeightTwists.HboundEqn
import P.ShafarevichVarieties.SmallHeightTwists.RedRangeMap
import P.ShafarevichVarieties.SmallHeightTwists.BoundOneLeAbs
import P.ShafarevichVarieties.SmallHeightTwists.SmoothHypersurfaces
import P.ShafarevichVarieties.ComputableHeightBounds.SmoothHypersurfaces
import P.ShafarevichVarieties.DerivationsAtValuations.HFNatCastMem
import P.ShafarevichVarieties.SmallHeightTwists.MeasureIdealMap
import P.ShafarevichVarieties.SmallHeightTwists.SmoothHypersurfacesMap
import P.ShafarevichVarieties.SmallHeightTwists.CenterInvariant
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.BlUnits
import P.ShafarevichVarieties.SmallHeightTwists.BirationalCase
import P.ShafarevichVarieties.HypersurfaceFiniteness.ElimToFinsetMap
import P.ShafarevichVarieties.HypersurfaceFiniteness.AlgebraicClosureToAlgHomMap
import P.ShafarevichVarieties.HypersurfaceFiniteness.GenIdentityIndMap
import P.ShafarevichVarieties.HypersurfaceFiniteness.XNeTransNe
import P.ShafarevichVarieties.HypersurfaceFiniteness.Below
import P.ShafarevichVarieties.NonIsotrivialFamilies.SingleMembershipGenIdentityMap
import P.ShafarevichVarieties.HypersurfaceFiniteness.AckMembershipElimMap
import P.ShafarevichVarieties.HypersurfaceFiniteness.TopCharZero
import P.ShafarevichVarieties.HypersurfaceFiniteness.AlgebraMapCharZeroMap
import P.ShafarevichVarieties.HypersurfaceFiniteness.ArithmeticHyperbolic
import P.ShafarevichVarieties.HypersurfaceFiniteness.DomIndMap
import P.ShafarevichVarieties.HypersurfaceFiniteness.SmoothHypersurfacesBelow
import P.ShafarevichVarieties.HypersurfaceFiniteness.AckMembershipDivSelf
import P.ShafarevichVarieties.HypersurfaceFiniteness.CharZeroAlgebraMapMap

namespace SmoothHypersurfaces

theorem domProjectiveVarieties : TangentTangentSmoothHypersurfaces where
  globalInProof_3 := mvPolynomialMonomial_3
  flowInProof_4 := submoduleMatrixAckMembership
  hMap_86 := mvPolynomialSubtypeMap
  smoothHypersurfaces := smoothHypersurfaces_34
  intermediateFieldAlgebraicNumbers := smoothHypersurfaces_42
  transversalImpl := algebraMapAlgebraicClosureMap
  lift := liftInProof_9
  smoothHypersurfacesLift := smoothHypersurfacesLift_2
  globalInProof_6 := memCoeffMap
  base := baseInProof_3
  desc := fieldIdentityValuationSubringMap
  smoothHypersurfaces_8 := descPairIdentityMap
  flow := constantZeroAll
  smoothHypersurfaces_10 := nonnegIffMatrix
  positive := indCoeffIdentityMap
  hMap_90 := projectiveVarieties_11
  smoothHypersurfaces_16 := smoothHypersurfaces_13
  logIdentity_21 := mulPosPowPosMap
  hformHchart := rangeCoeffMap
  hMap_190 := indCharZeroMap
  core := coreInProof_39
  smoothHypersurfacesCore := coreInProof_66
  subInProof_61 := smoothHypersurfaces_14
  smoothHypersurfacesExplicitBounds := baseInProof_8
  cardBound := topSmoothHypersurfaces
  smoothHypersurfaces_5 := smoothHypersurfaces_17
  smoothHypersurfaces_3 := smoothHypersurfaces_15
  sizeRootImpl := smoothHypersurfaces_47
  specialiseImpl := genAlgebraicClosureMap
  hMap_110 := topMvPolynomialMap
  aMemIntermediateField := valuationIdentityNumberFieldMap
  resHuHcard := smoothHypersurfaces_29
  hMap_144 := impMapMulMap
  hMap_135 := smoothHypersurfaces_37
  reduced := smoothHypersurfaces_22
  traceDual := ackMembershipStarIdentityMap
  flowInProof_3 := smoothHypersurfaces_33
  dualBasis := redRangeMap
  algebraicIndependentGtIdeal := hboundEqn
  smoothHypersurfaces_9 := smoothHypersurfaces_31
  glue := boundOneLeAbs
  flowInProof_2 := smoothHypersurfaces_45
  trueGt := submoduleHFConditionMap
  szpiroCountSzpiroConjectureSharp := measureIdealMap
  szpiroCountSzpiroConjectureSharp_2 := smoothHypersurfacesMap
  finiteness := measureToFinsetMap
  szpiroConjectureSharpOverField := smoothHypersurfacesSzpiro
  smoothHypersurfacesQuantitative := birationalCase

theorem smoothHypersurfaces_25 : ComponentsSummandData where
  hMap_189 := genSubmonoidMap
  hMap_183 := rangeIdentitySingleMembershipMap
  smoothHypersurfacesQuantitative_3 := fieldMvPolynomialMap

theorem framesData : FramesData where
  smoothHypersurfaces_2 := elimToFinsetMap
  smoothHypersurfaces_6 := algebraicClosureToAlgHomMap
  submoduleChart := logInProof_97
  reg := ackMembershipElimMap
  compactnessInProof_2 := topCharZero
  flowInProof := genIdentityIndMap
  submonoidCondition_2 := algebraMapCharZeroMap
  hMap_77 := arithmeticHyperbolic_5
  mvPolynomialDistinct := domIndMap
  below := smoothHypersurfacesBelow
  explicitConstantsForm := ackMembershipDivSelf
  globalInProof_8 := belowInProof_11
  smoothHypersurfacesQuantitative_2 := charZeroAlgebraMapMap
  hMap_191 := singleMembershipGenIdentityMap

theorem finiteness : MatrixHcritCondition := (szpiro_2 mvPolynomialIsHomogeneous_2 domProjectiveVarieties smoothHypersurfaces_25 framesData).1
theorem szpiroCountSzpiroConjectureSharp : ComputableNumberFieldCondition_2 := (szpiro_2 mvPolynomialIsHomogeneous_2 domProjectiveVarieties smoothHypersurfaces_25 framesData).2.1
theorem szpiroCountSzpiroConjectureSharp_2 : ComputableMvPolynomialCondition := (szpiro_2 mvPolynomialIsHomogeneous_2 domProjectiveVarieties smoothHypersurfaces_25 framesData).2.2.1
theorem szpiroConjectureSharpOverField : Quantitative.SzpiroImpl := (szpiro_2 mvPolynomialIsHomogeneous_2 domProjectiveVarieties smoothHypersurfaces_25 framesData).2.2.2.1
theorem smoothHypersurfacesQuantitative : Quantitative.NumberFieldHeightOneSpectrum_2 := (szpiro_2 mvPolynomialIsHomogeneous_2 domProjectiveVarieties smoothHypersurfaces_25 framesData).2.2.2.2.1
theorem smoothHypersurfacesQuantitative_3 : Quantitative.CharZeroIsAlgClosedCondition_25 := (szpiro_2 mvPolynomialIsHomogeneous_2 domProjectiveVarieties smoothHypersurfaces_25 framesData).2.2.2.2.2.1
theorem smoothHypersurfacesQuantitative_2 : Quantitative.MvPolynomialIdealCondition_3 := (szpiro_2 mvPolynomialIsHomogeneous_2 domProjectiveVarieties smoothHypersurfaces_25 framesData).2.2.2.2.2.2

end SmoothHypersurfaces
