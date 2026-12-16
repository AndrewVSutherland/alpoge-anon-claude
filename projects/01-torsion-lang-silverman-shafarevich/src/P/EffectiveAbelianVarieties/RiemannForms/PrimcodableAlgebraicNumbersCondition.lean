import P.EffectiveAbelianVarieties.CoordinateChartHeights.ValuationCondition

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField IntermediateField

abbrev AlgebraicNumbersCarrier : Type := List AlgebraicNumbers × List (List (AlgebraicNumbers × List ℕ))

def XIdentityGetCondition {K : snocLast} (x : AlgebraicNumbersCarrier) (A : OverSpecGrpGaloisData K) : Prop := (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  ∃ c : MatrixLinearIndependentCondition A.X (Fin x.1.length), c.AevalIdentityCondition (0 : MatrixMvPolynomialMatrixZeroLocus A).xIdentity_2 x.1.get ∧
    ∀ y : Fin x.1.length → AlgebraicNumbers, (∃ P : MatrixMvPolynomialMatrixZeroLocus A, c.AevalIdentityCondition P.xIdentity_2 y) ↔
      y ≠ 0 ∧ ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0

def DimCondition_2 (b n : ℕ) {K : snocLast} (A : OverSpecGrpGaloisData K) : Prop := dim A ≤ b ∧ ∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), n < E.p → MvPolynomialSubtypeCondition A w

def AlgebraicNumbersComputableCondition [Primcodable AlgebraicNumbers] (β : ℕ → ℕ) : Prop := ∃ R : AlgebraicNumbers × ℕ → List AlgebraicNumbersCarrier, Computable R ∧
  ∀ (α : AlgebraicNumbers) (n : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ n → Module.finrank ℚ ℚ⟮α⟯ ≤ min (β n) n → (discr ℚ⟮α⟯).natAbs ≤ n →
    (∀ x ∈ R (α, n), ∃ A : OverSpecGrpGaloisData ℚ⟮α⟯, DimCondition_2 (β n) n A ∧ XIdentityGetCondition x A) ∧
      ∀ A : OverSpecGrpGaloisData ℚ⟮α⟯, DimCondition_2 (β n) n A → ∃ x ∈ R (α, n), XIdentityGetCondition x A

def ComputableAlgebraicNumbersCondition [Primcodable AlgebraicNumbers] : Prop := (Computable₂ fun a b : AlgebraicNumbers => a + b) ∧ Computable₂ fun a b : AlgebraicNumbers => a * b

def PrimcodableAlgebraicNumbersCondition : Prop := (∃ _ : Primcodable AlgebraicNumbers, ComputableAlgebraicNumbersCondition) ∧ ∀ [Primcodable AlgebraicNumbers], ComputableAlgebraicNumbersCondition →
  (IsWeightedHomogeneousLogHeightTheory.valuationInProof → ∀ b, AlgebraicNumbersComputableCondition fun _ => b) ∧ (IsWeightedHomogeneousLogHeightTheory.ComputableCondition → AlgebraicNumbersComputableCondition id)

end ExplicitAbelianVarieties
