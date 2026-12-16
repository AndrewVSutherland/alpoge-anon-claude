import P.ExplicitAbelianVarieties.SearchProcedure.AlgebraicNumbersFixedClassesPadic
import P.ExplicitAbelianVarieties.SearchProcedure.FoundationsLemmas
import P.ExplicitAbelianVarieties.SearchProcedure.PartRfind

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open AckCondition

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def NumberFieldBasisCondition_11 : Prop :=
  ∀ e C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → ∀ (K : intermediateFieldInProof_5) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encodableEncode β δ) →
      (∀ x ∈ explicitConstantsForm_4 T e C δ b, ∃ A : OverSpecGrpData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A ∧
        XIdentityGetCondition (x.subInProof_8 β) A) ∧
        ∀ A : OverSpecGrpData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A → ∃ x ∈ explicitConstantsForm_4 T e C δ b,
          XIdentityGetCondition (x.subInProof_8 β) A

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
