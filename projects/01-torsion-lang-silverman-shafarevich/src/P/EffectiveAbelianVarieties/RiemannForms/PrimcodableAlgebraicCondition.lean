import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.PrimcodableAlgebraicCondition

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField IntermediateField

def AlgebraicNumbersNumberFieldCondition_2 (R : (AlgebraicNumbers × AlgebraicNumbers) × ℕ → List AlgebraicNumbersCarrier) (b : ℕ) : Prop :=
  ∀ (α δ : AlgebraicNumbers) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (∀ x ∈ R ((α, δ), b), ∃ A : OverSpecGrpGaloisData ℚ⟮α⟯, AlgebraicNumbersFixedClassesPadic b δ A ∧ XIdentityGetCondition x A) ∧
      ∀ A : OverSpecGrpGaloisData ℚ⟮α⟯, AlgebraicNumbersFixedClassesPadic b δ A → ∃ x ∈ R ((α, δ), b), XIdentityGetCondition x A

def PrimcodableAlgebraicCondition : Prop := (∃ _ : Primcodable AlgebraicNumbers, ComputableAlgebraicNumbersCondition) ∧ ∀ [Primcodable AlgebraicNumbers], ComputableAlgebraicNumbersCondition →
  (IsWeightedHomogeneousLogHeightTheory.valuationInProof → ∀ b, ∃ R, Computable R ∧ AlgebraicNumbersNumberFieldCondition_2 R b) ∧
    (IsWeightedHomogeneousLogHeightTheory.ComputableCondition → ∃ R, Computable R ∧ ∀ b, AlgebraicNumbersNumberFieldCondition_2 R b)

end ExplicitAbelianVarieties
