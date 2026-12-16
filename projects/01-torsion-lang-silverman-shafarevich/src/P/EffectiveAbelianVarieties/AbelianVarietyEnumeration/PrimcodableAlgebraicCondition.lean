import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.PrimcodableAlgebraicCondition2

namespace AbelianVarietyEnumeration

open CategoryTheory NumberField IntermediateField Module

def NumberFieldFinrankCondition_98 (L : (Algebraic × Algebraic) × ℕ → List (List Algebraic × List (List (Algebraic × List ℕ))))
    (b : ℕ) : Prop := NumberFieldFinrankCondition_197 L b ∧ ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
  (L ((α, (δ : ℚ⟮α⟯)), b)).Pairwise fun x y => ∀ A B : AbelianVariety ℚ⟮α⟯, XIdentityGetCondition x A → XIdentityGetCondition y B →
    IsEmpty (A.toGrp ≅ B.toGrp)

def PrimcodableAlgebraicCondition_3 : Prop := ∀ [Primcodable Algebraic], ComputableAlgebraicNumbersCondition →
  (IsWeightedHomogeneousLogHeightTheory.valuationInProof → ∀ b, ∃ L, Computable L ∧ NumberFieldFinrankCondition_98 L b) ∧
    (IsWeightedHomogeneousLogHeightTheory.ComputableCondition → ∃ L, Computable L ∧ ∀ b, NumberFieldFinrankCondition_98 L b)

end AbelianVarietyEnumeration
