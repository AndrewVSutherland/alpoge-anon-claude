import P.EffectiveAbelianVarieties.RiemannForms.PrimcodableAlgebraicCondition
import P.EffectiveAbelianVarieties.RiemannForms.ComputableMatrixConditionCondition

namespace ExplicitAbelianVarieties

open Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField IntermediateField

def AlgebraicNumbersNumberFieldCondition (R : (AlgebraicNumbers × AlgebraicNumbers) × ℕ → List AlgebraicNumbersCarrier) (b : ℕ) : Prop := AlgebraicNumbersNumberFieldCondition_2 R b ∧
  ∀ (α δ : AlgebraicNumbers) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (R ((α, δ), b)).Pairwise fun x y => ∀ A B : OverSpecGrpGaloisData ℚ⟮α⟯, XIdentityGetCondition x A → XIdentityGetCondition y B → ¬ IsomorphicImpl A B

def PrimcodableAlgebraicCondition_3 : Prop := ∀ [Primcodable AlgebraicNumbers], ComputableAlgebraicNumbersCondition →
  (IsWeightedHomogeneousLogHeightTheory.valuationInProof → ∀ b, ∃ R, Computable R ∧ AlgebraicNumbersNumberFieldCondition R b) ∧
    (IsWeightedHomogeneousLogHeightTheory.ComputableCondition → ∃ R, Computable R ∧ ∀ b, AlgebraicNumbersNumberFieldCondition R b)

variable (β : ℕ → ℕ)

def ComputableComplexCondition_3 : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n k, NumberFieldAlgebraicNumbersCondition_2 (β n) n fun {K A e g} F =>
  ∀ (B : OverSpecGrpGaloisData K) (F' : AlgebraicNumbersChartOpensComplex B e g) χ E E', AlgebraicNumbersCondition_2 χ → MatrixAlternatingPosDefComplexData F.complex E k.factorial →
    MatrixAlternatingPosDefComplexData F'.complex E' k.factorial → (∀ s, ComplexCondition (F.law s) (χ s) E E) →
    (∀ s, ComplexCondition (F'.law s) (χ s) E' E') → IsomorphicImpl A B → ∃ a : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, IsUnit a ∧
      ComplexCondition_2 F.complex F'.complex a ∧ (∀ s, ComplexCondition_3 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef

def AlgebraicNumbersComputableCondition_2 [Primcodable AlgebraicNumbers] : Prop := ∃ T : (AlgebraicNumbers × ℕ) × AlgebraicNumbersCarrier × AlgebraicNumbersCarrier → Bool, Computable T ∧
  ∀ (α : AlgebraicNumbers) (n : ℕ) [NumberField ℚ⟮α⟯] x y (A B : OverSpecGrpGaloisData ℚ⟮α⟯), 2 ≤ n → Module.finrank ℚ ℚ⟮α⟯ ≤ min (β n) n →
    (discr ℚ⟮α⟯).natAbs ≤ n → DimCondition_2 (β n) n A → DimCondition_2 (β n) n B → XIdentityGetCondition x A → XIdentityGetCondition y B →
      (T ((α, n), x, y) = true ↔ IsomorphicImpl A B)

end ExplicitAbelianVarieties
