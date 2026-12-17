import P.SiegelModularVarieties.UniformOptimalBounds.DetIdentityLeM
import P.SiegelModularVarieties.UniformOptimalBounds.UnivMaxIdentity
import P.SiegelModularVarieties.UniformOptimalBounds.AckAckLeAck2
import P.SiegelModularVarieties.UniformOptimalBounds.BlockDiagonalToBlocksFromBlocks
import P.SiegelModularVarieties.UniformOptimalBounds.SliceInf
import P.SiegelModularVarieties.UniformOptimalBounds.SingleMulRightSingleMul
import P.SiegelModularVarieties.UniformOptimalBounds.GenMembership
import P.SiegelModularVarieties.UniformOptimalBounds.FinSuccEquivOptionCongr
import P.SiegelModularVarieties.UniformOptimalBounds.SliceUpdateEqSelf
import P.SiegelModularVarieties.UniformOptimalBounds.MulMemMulSpanMulSpan
import P.SiegelModularVarieties.UniformOptimalBounds.Proved
import P.SiegelModularVarieties.UniformOptimalBounds.SubringLinearMap
import P.SiegelModularVarieties.UniformOptimalBounds.PowMemPowSubfield
import P.SiegelModularVarieties.UniformOptimalBounds.FinSuccEquivLeAleph0IffSetCountable
import P.SiegelModularVarieties.UniformOptimalBounds.RenameHomogeneousComponentHomogeneousComponentIsHomogeneous
import P.SiegelModularVarieties.UniformOptimalBounds.ComputableConditionGood

set_option autoImplicit false
namespace SiegelOptimalBounds.EffectiveCaseTorsionCondition
open SiegelModularVarieties SiegelZilberPink

theorem rangeIdentityRoot : X.SubMembershipSubgroupCondition_6 := X.univMaxIdentity rangeIdentity_2 coefficientNormSubgroupRel_2 SiegelOptimalBounds.rootInProof_2

theorem schemeSetting_2 : ValuationConditionSubmoduleCondition :=
  have c := P.elimEqMonomial J.schemeSetting
  sumMemSubmodule_2.schemeSetting_2 J.schemeSetting sumMemSubmodule_2.padEtaleLam (sumMemSubmodule_2.aevalEqPolynomial J.schemeSetting c sumMemSubmodule_2.padEtaleLam (P.schemeSettingExpSym J.schemeSetting c P.castNeZeroSumUnivFour sumMemSubmodule_2.padEtaleLam)) (sumMemSubmodule_2.algebraMapEqHahnSeries_5 J.schemeSetting c sumMemSubmodule_2.padEtaleLam)

theorem rootAckCondition : AckCondition_2 :=
  have b := U.IdealInjectiveCondition.detEqFromCols (schemeSettingCoefficientNorm ⟨⟩)
  have g := U.SubfieldSubringCondition.genMembership_3 rangeIdentity_2 b
  have l := U.SubringSubCondition.subringLinearMap rangeIdentity_2 (submoduleMatrixCoefficientNorm_5 ⟨⟩) (submoduleMatrixCoefficientNorm_7 ⟨⟩) (coefficientNormMvPolynomial_2 ⟨⟩) (submoduleMatrixSubgroup_4 ⟨⟩) U.MvPolynomialTopCondition.thetaLevelChangeIdentities
  U.top
    (U.hImageDisjoint.lowGen rangeIdentity_2 (submoduleMatrixHselfUnfold_3 ⟨⟩) b (U.LieFinrankCondition.polynomialConditionArithmetic (hselfUnfoldAllData ⟨⟩) (hselfUnfold_4 ⟨⟩) (hselfUnfold_3 ⟨⟩) (mvPolynomialInProof_62 ⟨⟩) b)
      (U.SingleMulRightSingleMulTheory.subIffLeExp rangeIdentity_2 (hselfUnfoldAllData ⟨⟩) (submoduleMatrixHselfUnfold_3 ⟨⟩) b) g
      (U.SubringContainsSpecialLinear.univInProof_3 (submoduleMatrix_34 ⟨⟩) (submoduleMatrixHselfUnfold_2 ⟨⟩) (submoduleMatrixHselfUnfold ⟨⟩) (submoduleMatrix_42 ⟨⟩)))
    l (U.SubringContainsSpecialLinear_3.lamInProof_9 rangeIdentity_2 b g U.subalgebraInProof_2.grImpl U.MvPolynomialTopCondition.thetaLevelChangeIdentities)
    (U.SubringContainsSpecialLinear_2.subringLinearMap rangeIdentity_2 (submoduleMatrixCoefficientNorm_5 ⟨⟩) (submoduleMatrixCoefficientNorm_7 ⟨⟩) (coefficientNormMvPolynomial_2 ⟨⟩) (submoduleMatrixSubgroup_4 ⟨⟩) U.subalgebraInProof_2.grImpl U.MvPolynomialTopCondition.thetaLevelChangeIdentities l) (U.SubringContainsSpecialLinear_4.traceIdentity_3 J.iffSchemeSetting rangeIdentity_2)
    (U.computableConditionGood rangeIdentity_2 J.iffSchemeSetting coefficientNormSubgroupRel_2 coefficientNormSubmodule schemeSetting_2 allInProof sumMemSubmodule_2.logLeFinrank (MumfordTateBounds.cardMembershipSubmoduleMatrix J.subIffFrame cardToSubmodule)
      (sumMemSubmodule_2.eqn (powerSeriesSubIff ⟨⟩) sumMemSubmodule_2.cut) J.subIff_4 (MumfordTateBounds.keySubalgebraCardMembership J.subIffFrame))

end SiegelOptimalBounds.EffectiveCaseTorsionCondition
