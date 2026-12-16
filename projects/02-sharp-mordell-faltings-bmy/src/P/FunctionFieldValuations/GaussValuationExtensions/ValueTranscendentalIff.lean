import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData
import P.FunctionFieldValuations.GaussValuationExtensions.ResidueFieldValuation
import P.FunctionFieldValuations.GaussValuationExtensions.BijectiveKerIff

namespace Arithmetic.FunctionFieldValuations

theorem valueTranscendentalIff (_h : CardBoundContractData) : SubSumMatrixCases := by
  intro K L _ _ _ _ _ _ W hW
  have h1 := ResidueFieldResidueTheory.isAlgClosedResidueField_4 W
  have h2 := ResidueFieldResidueTheory.charZeroResidueField W hW
  refine ⟨h1, h2, fun V => ⟨ResidueFieldResidueTheory.instMulIdentityCard V, ResidueFieldResidueTheory.valueImpl V, ResidueFieldResidueTheory.transcendentalIff V,
    fun x hx => ⟨ResidueFieldResidueTheory.transcendentalInProof_19 V hx, ResidueFieldResidueTheory.algebraicIndependentIdentity V hx⟩⟩, fun b => ?_, fun Q => ResidueFieldResidueTheory.bijectiveKerIff_2 Q⟩
  have := ResidueFieldResidueTheory.instMulIdentityCard b.1
  exact ResidueFieldResidueTheory.polynomialIdentityIff_2 b

end Arithmetic.FunctionFieldValuations
