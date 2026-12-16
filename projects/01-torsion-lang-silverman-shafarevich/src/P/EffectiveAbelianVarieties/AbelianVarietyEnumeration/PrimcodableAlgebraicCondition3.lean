import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.EnumerationAndPeriodStatements

namespace AbelianVarietyEnumeration

open NumberField IntermediateField Module

def AbelianVariety.AlgebraicNumbersFixedClassesPadic {K : Ground} (A : AbelianVariety K) (b : ℕ) (δ : 𝓞 K) : Prop :=
  A.dimension ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.MvPolynomialSubtypeCondition w

def NumberFieldFinrankCondition_238 (L : (Algebraic × Algebraic) × ℕ → List (List Algebraic × List (List (Algebraic × List ℕ))))
    (b : ℕ) : Prop :=
  ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
    (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : AbelianVariety ℚ⟮α⟯, A.AlgebraicNumbersFixedClassesPadic b (2 * δ) ∧ XIdentityGetCondition x A) ∧
      ∀ A : AbelianVariety ℚ⟮α⟯, A.AlgebraicNumbersFixedClassesPadic b (2 * δ) → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), XIdentityGetCondition x A

def PrimcodableAlgebraicCondition_2 : Prop := ∀ [Primcodable Algebraic], ComputableAlgebraicNumbersCondition →
  (IsWeightedHomogeneousLogHeightTheory.valuationInProof → ∀ b, ∃ L, Computable L ∧ NumberFieldFinrankCondition_238 L b) ∧
    (IsWeightedHomogeneousLogHeightTheory.ComputableCondition → ∃ L, Computable L ∧ ∀ b, NumberFieldFinrankCondition_238 L b)

end AbelianVarietyEnumeration
