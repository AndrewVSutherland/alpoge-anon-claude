import P.SiegelModularVarieties.ThetaSeriesAnalysis.CardMembershipAlg
import P.SiegelModularVarieties.ThetaSeriesAnalysis.CoefficientNormHselfUnfold
import P.SiegelModularVarieties.ThetaSeriesAnalysis.LogBound
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ElimEqMonomial
import P.SiegelModularVarieties.ThetaSeriesAnalysis.MvPolynomialAeval

set_option autoImplicit false
namespace SiegelOptimalBounds.J
open SiegelModularVarieties SiegelZilberPink

theorem schemeSetting : P.ExpSymExpCondition := P.M.nonnegativeUnfold (expSummableAllData ⟨⟩)
theorem iffSchemeSetting (g M : ℕ) (hM : 0 < M) (T : Finset (toLexInProof g M)) : T ∈ univFilter_2 g M ↔ GaloisOrbitLemmas.CardSubalgebraCondition T :=
  univFilterIff.trans (SchemeSettingImpl.iffToNatMulIff hM T)
theorem subIff_4 : SubringValuationConditionCondition := coefficientNormHselfUnfold_15 cardFactorialCoefficientNorm.2.2.2.2.2.1 MumfordTateBounds.cardMembershipHcomap

structure TopGoodCutEqnData : Prop where
  top : HImageDisjointAckConditionCondition
  good : SubMembershipValuationCondition
  padEtaleLam : P.SubmoduleNonnegativeCondition
  aevalEqPolynomial : P.ValuationConditionMvPolynomial_2
  algebraMapEqHahnSeries_5 : P.SymCondition_6
  schemeSetting_2 : P.SymCondition_7
  logLeFinrank : BinaryPolynomialTopCondition
  toSubmoduleLieMem : ContainsSpecialLinearCardCondition_20
  cut : Q.ContainsSpecialLinearCardCondition_19
  eqn : Q.mvPolynomialAeval_10

theorem schemeSettingTop (o : TopGoodCutEqnData) : ComputableNumberFieldCondition :=
  have c := P.elimEqMonomial schemeSetting
  o.top o.good fieldIdentityRangeIdentity coefficientNormSubmodule
    (o.schemeSetting_2 schemeSetting o.padEtaleLam (o.aevalEqPolynomial schemeSetting c o.padEtaleLam (P.schemeSettingExpSym schemeSetting c P.castNeZeroSumUnivFour o.padEtaleLam)) (o.algebraMapEqHahnSeries_5 schemeSetting c o.padEtaleLam)) allInProof o.logLeFinrank
    (MumfordTateBounds.cardMembershipSubmoduleMatrix subIffFrame o.toSubmoduleLieMem) (o.eqn (powerSeriesSubIff ⟨⟩) o.cut) subIff_4 (MumfordTateBounds.keySubalgebraCardMembership subIffFrame)

end SiegelOptimalBounds.J
