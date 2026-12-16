import P.SiegelModularVarieties.EtaleCoordinates.AllData
import P.SiegelModularVarieties.UniformOptimalBounds.AbcStatementUniform

set_option autoImplicit false
namespace SiegelOptimalBounds
open SiegelZilberPink

theorem rangeIdentity_2 : subgroupRingAut :=
  ⟨schemeSettingCoefficientNorm ⟨⟩, hselfUnfold_2 ⟨⟩, hselfUnfold_3 ⟨⟩, mvPolynomialInProof_62 ⟨⟩, mvPolynomialHcMin_3 ⟨⟩, submoduleMatrix_80 ⟨⟩,
   coefficientNormHselfUnfold_4 ⟨⟩, submoduleMatrix_39 ⟨⟩, submoduleMatrixCoefficientNorm_4 ⟨⟩, submoduleMatrix_44 ⟨⟩, submoduleMatrix_34 ⟨⟩, submoduleMatrixHselfUnfold_2 ⟨⟩,
   subgroupInProof_33 ⟨⟩, submoduleMatrixHselfUnfold ⟨⟩, submoduleMatrix_29 ⟨⟩, binaryPolynomial_2 ⟨⟩, subIff_13 ⟨⟩, submoduleMatrixBinaryPolynomial_2 ⟨⟩,
   allDataHcomapRange ⟨⟩, powerSeriesCoefficientNorm ⟨⟩, submoduleMatrix_42 ⟨⟩, hselfUnfoldMvPolynomial ⟨⟩, hselfUnfoldMvPolynomial_3 ⟨⟩, submoduleMatrixHselfUnfold_4 ⟨⟩,
   submoduleMatrixSubgroup_6 ⟨⟩, coefficientNormHselfUnfold_3 ⟨⟩⟩
theorem fieldIdentityRangeIdentity : SequenceOfBlowupsSubmoduleCondition := fieldIdentity rangeIdentity_2
theorem iocLeB : UniformImpl := abcStatementUniform rangeIdentity_2 (schemeSettingHcHbase ⟨⟩) (coefficientNormInProof_7 ⟨⟩) (countLie ⟨⟩) (subIffBoundBound ⟨⟩)

end SiegelOptimalBounds
