module
public import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition6

public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.SizeCalculus

namespace SupportMapSubsetCompAevalTheory

theorem mvPolynomialEqAeval_5 {ι F : Type} [Field F] (T : Finset ι) (x : ι → F) (h : MvPolynomial ι ℤ)
    (H : MvPolynomial (Option T) ℤ) :
    aeval x (aeval (fun o : Option T => o.elim h fun t => X (t : ι)) H) =
      aeval (fun o : Option T => o.elim (aeval x h) fun t => x t) H := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext o
  cases o <;> simp

end SupportMapSubsetCompAevalTheory

theorem hEvalMvPolynomial : ArithmeticVariantsCondition_83 := by
  intro reflInProof_10 ofSymmApply hEvalConditionDen hEval_8 hEval ι F _ _ _ _ T ρ x h g hx ⟨W, hPolynomialGtAlgebraMap, hTotalDegreeLeG, hW⟩
  obtain ⟨β, hH0, carrierInProof_20, hminImpl⟩ := hEval_8 ι T W g hPolynomialGtAlgebraMap hTotalDegreeLeG
  obtain ⟨D, hD⟩ := ofSymmApply ι T ρ
  refine ⟨(mvPolynomialInProof_317 T W).coeff β, hH0, carrierInProof_20, ?_⟩
  rw [← SupportMapSubsetCompAevalTheory.mvPolynomialEqAeval_5]
  have key := hEvalConditionDen (MvPolynomial ι ℤ) F {i // i ∉ T} (aeval x).toRingHom (fun j => ρ j) (matrixMvPolynomial_13 T ρ).det D
    (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (mvPolynomialInProof_317 T W)) β
    (fun j => hx.1 j j.2) (reflInProof_10 ι F T ρ x hx) (fun k j => hD k j) ((hEval ι T ρ h W).trans hW)
    (fun β' hβ' => hminImpl β' (support_map_subset _ _ hβ'))
  simpa [coeff_map] using key

end Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
