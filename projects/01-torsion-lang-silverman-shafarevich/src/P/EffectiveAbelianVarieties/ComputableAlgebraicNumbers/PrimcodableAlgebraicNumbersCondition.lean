import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.PrimcodableAlgebraicCondition
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.IsAdmissible

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField IntermediateField

def PrimeAlgebraicNumbersCondition_3 (δ u : AlgebraicNumbers) (v : Set AlgebraicNumbers) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p),
  ‖ι δ‖ = 1 → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def PrimeAlgebraicNumbersCondition_4 (K : snocLast) (δ z : AlgebraicNumbers) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (γ : DualCondition K),
  ‖ι δ‖ = 1 → SubalgebraMatrixCondition ι 1 γ.1 → γ.1 z = z

structure SpacePtsConditionCondition.AlgebraicNumbersFixedClassesPadic {g k m : ℕ} (c : SpacePtsConditionCondition g k m) (K : snocLast) (δ : AlgebraicNumbers) : Prop where
  distIdentity_20 : ∀ a b : toLexInProof (Fin g) 8, PrimeAlgebraicNumbersCondition_3 δ (c.intermediateFieldInProof_3 a) (c.intermediateFieldInProof_3 '' {b' | ∃ t, SpanBoundArithmeticActionCondition.up b' = SpanBoundArithmeticActionCondition.up b + 2 • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t, SpanBoundArithmeticActionCondition.up l = (4 * denseInProof_2 g k) • (SpanBoundArithmeticActionCondition.up a + k • t) →
    ∀ i j, PrimeAlgebraicNumbersCondition_4 K δ (c.value i l / c.value j l)

def PrimcodableAlgebraicNumbersCondition_4 : Prop := ∀ [Primcodable AlgebraicNumbers], ComputableAlgebraicNumbersCondition →
  ∃ R : ((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ → List AlgebraicNumbersCarrier, Computable R ∧ ∀ α δ n g H,
    (∀ x ∈ R (((α, δ), n), g, H), ∃ k m, ∃ c : SpacePtsConditionCondition g k m, c.IsAdmissibleImpl ℚ⟮α⟯ n ∧ c.AlgebraicNumbersFixedClassesPadic ℚ⟮α⟯ δ ∧
      ∀ A : OverSpecGrpGaloisData ℚ⟮α⟯, c.DenMinpolyCondition A → XIdentityGetCondition x A) ∧
    ∀ k m (c : SpacePtsConditionCondition g k m), c.IsAdmissibleImpl ℚ⟮α⟯ n → c.AlgebraicNumbersFixedClassesPadic ℚ⟮α⟯ δ → c.MatrixDerivationCondition H →
      ∃ x ∈ R (((α, δ), n), g, H), ∀ A : OverSpecGrpGaloisData ℚ⟮α⟯, c.DenMinpolyCondition A → XIdentityGetCondition x A

end ExplicitAbelianVarieties
