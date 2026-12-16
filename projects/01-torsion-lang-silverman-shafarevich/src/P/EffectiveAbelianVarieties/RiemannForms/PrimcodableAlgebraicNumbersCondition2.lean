import P.EffectiveAbelianVarieties.RiemannForms.PrimcodableAlgebraicNumbersCondition
import P.EffectiveAbelianVarieties.RiemannForms.Factorial2
import P.EffectiveAbelianVarieties.RiemannForms.EvalIdentityFixCut

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField IntermediateField Finset

def factorialRange_2 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let D := BotLtDvdMulTheory.factorialInProof_4 (factorialInProof_21 b + ∑ g ∈ range (32 * b + 1), M g)
  D + ∑ g ∈ range (32 * b + 1), (M g ^ g * M g ^ g * (M g ^ g * M g ^ g) + ∑ d ∈ range (D + 1), C g d)

def factorialRange (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  factorialRange_2 (evalIdentityFixCut e) fun g => boundSizeFactorial e C g (evalIdentityFixCut e g)

def PrimcodableAlgebraicNumbersCondition_5 : Prop := ∀ [Primcodable AlgebraicNumbers], ComputableAlgebraicNumbersCondition →
  ∃ R : (ℕ × ℕ) × AlgebraicNumbers × ℕ → List AlgebraicNumbersCarrier, Computable R ∧ ∀ (b E : ℕ) (α : AlgebraicNumbers) (n : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ n →
    (∀ x ∈ R ((b, E), α, n), ∃ A : OverSpecGrpGaloisData ℚ⟮α⟯, DimCondition_2 b n A ∧ XIdentityGetCondition x A) ∧
      ∀ e C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → factorialRange e C b ≤ E → Module.finrank ℚ ℚ⟮α⟯ ≤ min b n →
        (discr ℚ⟮α⟯).natAbs ≤ n → ∀ A : OverSpecGrpGaloisData ℚ⟮α⟯, DimCondition_2 b n A → ∃ x ∈ R ((b, E), α, n), XIdentityGetCondition x A

end ExplicitAbelianVarieties
