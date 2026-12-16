import P.EffectiveAbelianVarieties.RiemannForms.PrimcodableAlgebraicNumbersCondition

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField IntermediateField

def AlgebraicNumbersFixedClassesPadic (b : ℕ) (δ : AlgebraicNumbers) {K : snocLast} (A : OverSpecGrpGaloisData K) : Prop :=
  dim A ≤ b ∧ ∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), ‖E.e δ‖ = 1 → MvPolynomialSubtypeCondition A w

def AlgebraicNumbersNumberFieldCondition_3 (R : (AlgebraicNumbers × AlgebraicNumbers) × ℕ → List AlgebraicNumbersCarrier) (b : ℕ) : Prop :=
  ∀ (α δ : AlgebraicNumbers) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (∀ x ∈ R ((α, δ), b), ∃ A : OverSpecGrpGaloisData ℚ⟮α⟯, AlgebraicNumbersFixedClassesPadic b (2 * δ) A ∧ XIdentityGetCondition x A) ∧
      ∀ A : OverSpecGrpGaloisData ℚ⟮α⟯, AlgebraicNumbersFixedClassesPadic b (2 * δ) A → ∃ x ∈ R ((α, δ), b), XIdentityGetCondition x A

def PrimcodableAlgebraicCondition_2 : Prop := ∀ [Primcodable AlgebraicNumbers], ComputableAlgebraicNumbersCondition →
  (IsWeightedHomogeneousLogHeightTheory.valuationInProof → ∀ b, ∃ R, Computable R ∧ AlgebraicNumbersNumberFieldCondition_3 R b) ∧
    (IsWeightedHomogeneousLogHeightTheory.ComputableCondition → ∃ R, Computable R ∧ ∀ b, AlgebraicNumbersNumberFieldCondition_3 R b)

end ExplicitAbelianVarieties
