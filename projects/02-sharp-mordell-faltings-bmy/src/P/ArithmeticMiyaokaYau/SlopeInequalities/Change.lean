import P.EffectiveLogDerivatives.TangentVectorBounds.JumpConst
import P.PointedCurveHeights.CurvesDiscsAndForms.EffectiveShafarevich
import P.PointedCurveHeights.CurvesDiscsAndForms.Exists
import P.PointedCurveHeights.NodalFamilyLemmas.SzpiroCount
import P.ArithmeticMiyaokaYau.SlopeInequalities.Arithmetic2
import P.ArithmeticMiyaokaYau.SlopeInequalities.SubmoduleValuationSubring
import P.CurvesOverFunctionFields.ChernInequality.DoneNodal
import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

namespace Arithmetic.Parshin.SectionsConesFramesSeparatesData

open SmoothCurve

theorem arithmeticInProof_135 : IntermediateFieldAdjoinCondition_3 := basicDivEqInvMul TangentVectorBounds.localResolutionDataNeZero.2.1

theorem ackGt_2 (g : ℕ) (h : 2 ≤ g) : NumberFieldSmoothCurveCondition g := effectiveShafarevich.ackGt_2 h

theorem schemeInProof : Scheme.CMFieldPropertiesCentreSmoothCurve :=
  have a := mapZeroBeforeSingle.compactnessRegSpecialise (filterInProof_2.before filterGenus)
  have b := NodalFamilyLemmas.submoduleSubfield_10 submoduleSubfield_12 a MilnorWood.CoversAndRothBounds.algebraMapLogHeightZero
  have s := NodalFamilyLemmas.filterInProof_2
  ⟨a.words', a.valuationLtOne_25, a.sections', a.dimensionInProof_20, a.dimensionInProof_21, a.dimensionInProof_2, b.fieldInProof_2, b.fieldInProof_3,
    submoduleSubfield_12.branchInProof_11 a b.openPartialHomeomorphEqTarget, b.powers, b.fieldInProof_5, a.dimensionInProof, a.dimensionInProof_4, a.dimensionInProof_5,
    a.dimensionInProof_13, a.dimensionInProof_25, s.restrictInProof_35 b, s.restrictInProof_25 b, s.restrictInProof_13 b (s.restrictInProof_17 b), s.restrictInProof_34 b⟩

theorem rootIff_2 : IndependentGeneratorDimensionData ∧ NodalFamilyLemmas.PresentationDerivationCondition ∧ NodalFamilyLemmas.ComplexCarrier ∧ NodalFamilyLemmas.MatrixMvPolynomialCondition_2 ∧ NodalFamilyLemmas.DerivationConditionIdealCondition :=
  have a := filterInProof_2.before filterGenus
  have b := NodalFamilyLemmas.submoduleSubfield_10 submoduleSubfield_12 (mapZeroBeforeSingle.compactnessRegSpecialise a) MilnorWood.CoversAndRothBounds.algebraMapLogHeightZero
  have s := NodalFamilyLemmas.filterInProof_2
  ⟨a, s.restrictInProof_17 b, s.restrictInProof_35 b, s.restrictInProof_25 b, s.restrictInProof_16 b⟩

theorem change : PerfectFieldIsAlgebraicCondition := arithmeticSmoothCurve

end Arithmetic.Parshin.SectionsConesFramesSeparatesData
