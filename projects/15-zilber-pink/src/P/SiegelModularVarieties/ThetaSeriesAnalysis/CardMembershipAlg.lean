import P.SiegelModularVarieties.EtaleCoordinates.AllData
import P.SiegelModularVarieties.ThetaCharacteristicMaps.NontrivialTensorProduct
import P.EllipticTranscendence.UnlikelyIntersections.CardMembership
import P.SiegelModularVarieties.UniformOptimalBounds.IocLeB
import P.SiegelModularVarieties.ThetaSeriesAnalysis.All2
import P.SiegelSubdomainBounds.MumfordTateBounds.CardFactorialCoefficientNorm
import P.SiegelSubdomainBounds.MumfordTateBounds.PowBoundCardMembership
import P.SiegelModularVarieties.AnalyticDiscs.CoefficientNormSubmoduleSym
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ExpSym
import P.SiegelModularVarieties.ThetaSeriesAnalysis.MvPolynomialEqDet

set_option autoImplicit false
namespace SiegelOptimalBounds.J
open SiegelModularVarieties SiegelZilberPink

theorem subIffFrame : MumfordTateBounds.Frame :=
  ⟨coefficientNormInProof_6 ⟨⟩, schemeSettingCoefficientNorm ⟨⟩, allDataHselfUnfold ⟨⟩, hselfUnfoldAllData ⟨⟩, hselfUnfold_2 ⟨⟩, hselfUnfold_6 ⟨⟩, hselfUnfold_4 ⟨⟩, hselfUnfold_5 ⟨⟩, hselfUnfold_3 ⟨⟩, mvPolynomialAllData ⟨⟩,
    mvPolynomialInProof_62 ⟨⟩, mvPolynomialHcMin_3 ⟨⟩, mvPolynomialHcMin_2 ⟨⟩, mvPolynomialHcMin ⟨⟩, mvPolynomialInProof_171 ⟨⟩, hcMinCoefficientNorm ⟨⟩, coefficientNormHselfUnfold_6 ⟨⟩, coefficientNormHselfUnfold_4 ⟨⟩, schemeSettingSubmoduleMatrix_2 ⟨⟩,
    schemeSettingHcHbase ⟨⟩, coefficientNormInProof_7 ⟨⟩, coefficientNormSchemeSetting ⟨⟩, coefficientNormSubmoduleMatrix_2 ⟨⟩, hselfUnfoldMvPolynomial_2 ⟨⟩⟩

theorem cardMembershipAlg_3 : ModularOptimalSubvarieties.SubmoduleCardCondition_6 :=
  have h := MaxSynthPendingDepthDifferentiableTheory.ArithmeticCondition_6.cardMembership
  have l := ModularOptimalSubvarieties.ArithmeticCondition_6.cardMembership
  l.logLeFinrank h.alg (l.coeffEqSupport h.alg h.reg) (l.low h.alg
    (h.hyp h.alg (h.degreeEqPow h.alg (h.step h.alg h.exit h.lan)) h.det h.reg) (l.fork l.rel l.lift))

end SiegelOptimalBounds.J
