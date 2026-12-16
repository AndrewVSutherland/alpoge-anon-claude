import P.ExplicitAbelianVarieties.SearchProcedure.AlgebraicNumbersFixedClassesPadic
import P.ExplicitAbelianVarieties.SearchProcedure.FoundationsLemmas
import P.ExplicitAbelianVarieties.SearchProcedure.PartRfind
import P.ExplicitAbelianVarieties.SearchProcedure.ExplicitConstantsForm2

open ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Finset AckCondition

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def NumberFieldBasisCondition_2 : Prop :=
  ∀ e C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → ∀ (K : intermediateFieldInProof_5) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encodableEncode β δ) →
      (∀ x ∈ explicitConstantsForm_3 T δ e C b, ∃ A : OverSpecGrpData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A ∧
        XIdentityGetCondition (x.subInProof_8 β) A) ∧
        (∀ A : OverSpecGrpData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A → ∃ x ∈ explicitConstantsForm_3 T δ e C b,
          XIdentityGetCondition (x.subInProof_8 β) A) ∧
          ∀ x ∈ explicitConstantsForm_3 T δ e C b, ∀ y ∈ explicitConstantsForm_3 T δ e C b, ∀ A B : OverSpecGrpData K,
            XIdentityGetCondition (x.subInProof_8 β) A → XIdentityGetCondition (y.subInProof_8 β) B → IsomorphicImpl A B → x = y

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
