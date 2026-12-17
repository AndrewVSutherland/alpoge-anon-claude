import P.ArithmeticMiyaokaYau.NodalCharts.HpropClosedCondition
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.ArithmeticSchemeSetting2
import P.ArithmeticMiyaokaYau.NodalCharts.DerivativeOfNatDerivativeXPow

namespace Arithmetic.Parshin.SchemeSetting

theorem subalgebraInProof_35 : SchemeBranchSmoothCurveIntegralData :=
  have a := SmoothCurve.mapZeroBeforeSingle.compactnessRegSpecialise (SmoothCurve.filterInProof_2.before SmoothCurve.filterGenus)
  have b := SmoothCurve.NodalFamilyLemmas.submoduleSubfield_10 SmoothCurve.submoduleSubfield_12 a MilnorWood.CoversAndRothBounds.algebraMapLogHeightZero
  have s := SmoothCurve.NodalFamilyLemmas.filterInProof_2
  have u := s.restrictInProof_8 b
  have v := s.restrictInProof_11 b u
  ⟨SectionsConesFramesSeparatesData.schemeInProof, SectionsConesFramesSeparatesData.evalEqPow.aevalEqAlgebraMap, SectionsConesFramesSeparatesData.change, a.dimensionInProof_8, a.dimensionInProof_24, SmoothCurve.submoduleSubfield_12.branchInProof_4 a, b.openPartialHomeomorphEqTarget,
    SmoothCurve.submoduleSubfield_12.branchInProof_3 a, s.restrictInProof_30 b, s.restrictInProof_32 b, s.restrictInProof_16 b,
    SmoothCurve.NodalFamilyLemmas.nodalFamilyFacts.integralInProof_5, u, v, s.restrictInProof_22 b, s.arithmeticCondition_24 b u v, s.restrictInProof_10 b u v,
    s.restrictInProof_24 b⟩

theorem modelIdentities : SectionIdentities ∧ DegreeIdentities ∧ NodeIdentities ∧ RankEq :=
  ⟨arithmeticSchemeSetting_8 subalgebraInProof_35, arithmeticSchemeSetting_14 subalgebraInProof_35, appIdentityFibreFlat subalgebraInProof_35, arithmeticSchemeSetting_11 subalgebraInProof_35⟩

theorem placeDistinct : SubmoduleFieldFieldCondition ∧ ValuationSubringIsDiscreteCondition_2 ∧ NumberFieldSmoothCurveCondition_25 ∧ NumberFieldSmoothCurveCondition_18 ∧ MatrixConditionFinrankCondition ∧ ArithmeticSchemeSettingCondition_2 :=
  ⟨arithmeticSchemeSetting_10 subalgebraInProof_35, hqAlgebraize_2 subalgebraInProof_35, fibreFlatIntegralCondition_2 subalgebraInProof_35, fibreFlatIntegralCondition subalgebraInProof_35, appIdentityFibreFlat_2 subalgebraInProof_35, arithmeticSchemeSetting_7 subalgebraInProof_35⟩

theorem row : PosMatrixSubData ∧ NumberFieldSmoothCurveCondition_41 ∧ IntermediateFieldAlgebraicClosure :=
  arithmeticSchemeSetting_17 subalgebraInProof_35 rootIffScheme Parshin.exact genusEqLog szpiroConjectureSharpOverFieldDone doneScheme_2 doneScheme schemeRootIff

theorem globalModel : GlobalModel := squarefreeMonicIdentity subalgebraInProof_35 SectionsConesFramesSeparatesData.rootIff_2.1 SectionsConesFramesSeparatesData.rootIff_2.2.1

end Arithmetic.Parshin.SchemeSetting
