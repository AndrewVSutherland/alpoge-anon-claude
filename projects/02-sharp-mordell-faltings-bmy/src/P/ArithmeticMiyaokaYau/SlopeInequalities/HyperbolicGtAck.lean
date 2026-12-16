import P.CurvesOverFunctionFields.HeightDuality.Done
import P.CanonicalClassInequality.LatticeChernInequality.Done
import P.ArithmeticMiyaokaYau.WronskianConditions.Done
import P.ArithmeticMiyaokaYau.SlopeInequalities.Val
import P.ArithmeticMiyaokaYau.BranchFrames.Done
import P.ArithmeticMiyaokaYau.SlopeInequalities.AddSubgroup
import P.CurvesOverFunctionFields.GaussValuations.Val
import P.ArithmeticMiyaokaYau.PlaceIntegrality.ConeFintypeDecEqLabelDataDone
import P.CurvesOverFunctionFields.ChernInequality.DoneNodal
import P.CanonicalClassInequality.IntersectionPairing.Done
import P.CanonicalClassInequality.NodalReduction.Done
import P.ArithmeticMiyaokaYau.NodalCharts.Done2
import P.ArithmeticMiyaokaYau.GaloisStablePoints.CardMap
import P.ArithmeticMiyaokaYau.SlopeInequalities.SMemEval
import P.CurvesOverFunctionFields.ChernInequality.ValDualIndex
import P.ArithmeticMiyaokaYau.FinitePlaceHeights.HaveIPrime
import P.ArithmeticMiyaokaYau.ResidueFieldModels.SchemeDone
import P.CanonicalClassInequality.NodeLengthInequality.Done
import P.CurvesOverFunctionFields.CurveUltraproducts.Val
import P.ArithmeticMiyaokaYau.FrameNormalForms.DualVal
import P.ArithmeticMiyaokaYau.SlopeInequalities.PlaceValCorePlaceData

namespace Arithmetic.Parshin

open PluricanonicalDegree SectionsConesFramesSeparatesData

theorem subgroupInProof_28 : NumberFieldHeightOneSpectrum :=
  ⟨PowBoundAddBoundLamSqLeData.valDualIndex, NodalReduction.done, Inter.done, LatticeChernInequality.done, CanonicalClassInequality.done, Val.bGt, Loc.done⟩

theorem haveIPrimePolynomialIdentity : PlaceValCorePlaceData :=
  ⟨haveIPrime, cardMap, fun c p v m => valInProof_11 c p v v.polynomialIdentity_7 m.pole, sMemEval, SpecialisationHeights.bGt, UnivFilterCondition.bGt, DataImpl.done, addSubgroupInProof_22⟩

theorem interDone : ArithmeticConditionCondition_7 ∧ BasisSubmoduleCondition ∧ BasisBoundConditionCondition :=
  ⟨Inter.done evalEqPow (NodalReduction.done evalEqPow), LatticeChernInequality.done evalEqPow PowBoundAddBoundLamSqLeData.valDualIndex⟩

theorem matrixRadicalArrGt (s : SubElimCondition.CharZeroIntermediateFieldCondition_10) : MvPolynomialIsHomogeneousCondition_6 := subgroupInProof_28.smoothHypersurfacesExplicitBounds evalEqPow s

theorem subgroupVariants (s : SubElimCondition.CharZeroIntermediateFieldCondition_10) (d : IntermediateFieldAdjoinCondition_3) : NumberFieldWeierstrassCurveCondition_5 ∧ NumberFieldFinrankCondition_44 :=
  differentialEqAevalAeval subgroupInProof_28 haveIPrimePolynomialIdentity evalEqPow (FunctionFieldCurves.VariantsImpl.done FunctionFieldCurves.detGtFromBlocks).2.2.1
    (ModuliHeights.HeightDuality.done evalEqPow.spanRange_3 evalEqPow.aevalEqAlgebraMap evalEqPow.heightInProof_3) s d

theorem compactnessRegSpecialise (k : Scheme.CMFieldPropertiesCentreSmoothCurve) (w : SmoothCurve.PerfectFieldIsAlgebraicCondition) : ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData :=
  have v := subgroupInProof_28.bGt evalEqPow
  have c := haveIPrimePolynomialIdentity.valInProof_3 evalEqPow.aevalEqAlgebraMap haveIPrime v (cardMap haveIPrime)
  have p := Scheme.evalEqUniv_2 k evalEqPow.aevalEqAlgebraMap
  ⟨evalEqPow.aevalEqAlgebraMap, v, Val.algebraMapHtdef Val.taylorIdentityGaussNormEqZeroIff, haveIPrime, c, hpreimageSubHbound evalEqPow.aevalEqAlgebraMap c.eq, coeffInProof_12 evalEqPow.aevalEqAlgebraMap haveIPrime, k, w,
    p.schemeInProof_5, p.schemeInProof_10, p.detIdentityLeM, p.schemeInProof_8, p.schemeInProof_3, p.schemeInProof_4, p.schemeInProof_9, p.schemeInProof_6, p.towerImpl, p.valuationConditionIff,
    p.schemeInProof_11, p.schemeInProof_7⟩

theorem pairIdentityIsAlgebraicZero (k : Scheme.CMFieldPropertiesCentreSmoothCurve) (w : SmoothCurve.PerfectFieldIsAlgebraicCondition) : NumberFieldSmoothCurveCondition_4 := (ConeFintypeDecEqLabelData.done (compactnessRegSpecialise k w)).1

theorem hyperbolicGtAck (k : Scheme.CMFieldPropertiesCentreSmoothCurve) (w : SmoothCurve.PerfectFieldIsAlgebraicCondition) (p : ∀ g, 2 ≤ g → SmoothCurve.NumberFieldSmoothCurveCondition g)
    (s : SubElimCondition.CharZeroIntermediateFieldCondition_10) (d : IntermediateFieldAdjoinCondition_3) : NumberFieldSmoothCurveCondition_6 ∧ NumberFieldSmoothCurveCondition_8 :=
  ⟨Scheme.done k evalEqPow.aevalEqAlgebraMap p (subgroupVariants s d).1, (ConeFintypeDecEqLabelData.done (compactnessRegSpecialise k w)).2 p (subgroupVariants s d).2⟩

end Arithmetic.Parshin
