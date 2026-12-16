import P.FunctionFieldValuations.GaussValuationExtensions.ValuationAlgebraMapCondition
import P.FunctionFieldValuations.GaussValuationExtensions.Valuation

namespace Arithmetic.FunctionFieldValuations
open InvMulLeOneOfLeToSubringTheory

theorem basicSmoothHypersurfaces (h : BasicContractData) : ValuationSubringIdealCondition_2 := by
  intro K L _ _ _ _ _ _ W hW f hf
  have hb := (h.basic K L W hW).2.2.1
  have g : ValuationAlgebraMapCondition_8 W f := fun V hV => ⟨(hb V).2.1, ((hb V).2.2.2 f hV).2⟩
  have ne := aevalToRingHom_5 h.smoothHypersurfaces_2 W hf
  have := AlgebraicFunctionFields.V.finiteDimensionalInProof hf
  obtain ⟨R, hR⟩ := comapEqMvPolynomial hf g ne
  have g' : valuationInProof W f R := ⟨ne.imp fun V hV => ⟨hV, (hR _).2 ⟨V, hV, rfl⟩⟩, fun x => (isIntegralIff_9 hR).2⟩
  refine ⟨preimageSubset hR, ne, boundBound_2 h hW f, normLeRep f, subringIff_18 h hW hf g', coeffMemW_2 h hW hf g', valuationMemSubring h hW hf g',
    fun V hV x hx => ?_, overIdentity hR⟩
  obtain ⟨s, h1, h2, h3⟩ := valuationEqMul_2 hR hV hx
  exact valuationEqSubring_2 g (valuationMemSubring h hW hf g') hV h1 h2 h3

end Arithmetic.FunctionFieldValuations
