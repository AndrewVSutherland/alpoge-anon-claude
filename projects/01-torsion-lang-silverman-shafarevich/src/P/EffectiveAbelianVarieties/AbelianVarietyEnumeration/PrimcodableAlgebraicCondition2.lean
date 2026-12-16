import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.PrimcodableAlgebraicCondition3

namespace AbelianVarietyEnumeration

open NumberField IntermediateField Module

def NumberFieldFinrankCondition_197 (L : (Algebraic × Algebraic) × ℕ → List (List Algebraic × List (List (Algebraic × List ℕ))))
    (b : ℕ) : Prop :=
  ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
    (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : AbelianVariety ℚ⟮α⟯, A.AlgebraicNumbersFixedClassesPadic b δ ∧ XIdentityGetCondition x A) ∧
      ∀ A : AbelianVariety ℚ⟮α⟯, A.AlgebraicNumbersFixedClassesPadic b δ → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), XIdentityGetCondition x A

def PrimcodableAlgebraicCondition : Prop := (∃ _ : Primcodable Algebraic, ComputableAlgebraicNumbersCondition) ∧ ∀ [Primcodable Algebraic],
  ComputableAlgebraicNumbersCondition → (IsWeightedHomogeneousLogHeightTheory.valuationInProof → ∀ b, ∃ L, Computable L ∧ NumberFieldFinrankCondition_197 L b) ∧
    (IsWeightedHomogeneousLogHeightTheory.ComputableCondition → ∃ L, Computable L ∧ ∀ b, NumberFieldFinrankCondition_197 L b)

end AbelianVarietyEnumeration
