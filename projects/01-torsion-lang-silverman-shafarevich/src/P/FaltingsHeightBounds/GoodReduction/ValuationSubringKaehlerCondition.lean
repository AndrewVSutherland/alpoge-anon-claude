module
public import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.ArithmeticAbelianHeightsCondition_12
open NumberField IsDedekindDomain Module
open scoped nonZeroDivisors

def NumberFieldHeightOneSpectrum_64 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (x : Fin g → K), IsTranscendenceBasis L x →
  IsSmoothPlace L O → (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) → ∃ T : Fin g → K, CommGroupTopologicalSpaceOpenData w O T

def NumberFieldHeightOneSpectrum_61 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K), IsSmoothPlace L O →
  (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) →
  ∀ y : K, y ≠ 0 → ∃ c : L, c ≠ 0 ∧ y / algebraMap L K c ∈ O ∧ algebraMap L K c / y ∈ O

def NumberFieldTopFormModelCondition_18 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : TopFormModel L K g) (ℓ : HeightOneSpectrum (𝓞 L) → ℝ), (Function.support ℓ).Finite →
  (∀ w, (ℓ w : EReal) ≤ m.eReal_2 w) → ((∑ᶠ w, ℓ w : ℝ) : EReal) ≤ m.eReal_4

def fractionalIdealCount {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) (I : FractionalIdeal (𝓞 L')⁰ L') : ℝ :=
  (FractionalIdeal.count L' w' I : ℝ) * placeOrder w (Ideal.absNorm w.asIdeal : L) /
    placeOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) * Real.log (Ideal.absNorm w.asIdeal)

def NumberFieldFractionalIdealCondition_6 : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  (I : FractionalIdeal (𝓞 L')⁰ L'), I ≠ 0 →
  ∃ selImpl : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 L'), (∀ w, IsAbovePlace w (selImpl w)) ∧
    (Function.support fun w => fractionalIdealCount w (selImpl w) I).Finite ∧
    (finrank ℚ L : ℝ) / finrank ℚ L' * Real.log (FractionalIdeal.absNorm I) ≤ ∑ᶠ w, fractionalIdealCount w (selImpl w) I

def NumberFieldIsAlgebraicCondition_3 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] (g : ℕ) (x : Fin g → K),
  (∀ y : K, IsAlgebraic L y → y ∈ Set.range (algebraMap L K)) → IsTranscendenceBasis L x →
  ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra L₁ K₁) (_ : Algebra K K₁),
    IsCompositum (algebraMap L L₁) (algebraMap L K) (algebraMap L₁ K₁) (algebraMap K K₁) ∧
    IsTranscendenceBasis L₁ (algebraMap K K₁ ∘ x)

def NumberFieldCondition_37 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (L₁ K₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] [Field K₁] [Algebra L₁ K₁] [Algebra K K₁]
  (L₃ K₃ : Type) [Field L₃] [NumberField L₃] [Algebra L L₃] [Field K₃] [Algebra L K₃] [Algebra L₃ K₃]
  [Algebra K K₃] [IsScalarTower L L₃ K₃] [IsScalarTower L K K₃]
  (w : HeightOneSpectrum (𝓞 L)) (w₁ : HeightOneSpectrum (𝓞 L₁)) (w₃ : HeightOneSpectrum (𝓞 L₃)),
  (∀ y : K, IsAlgebraic L y → y ∈ Set.range (algebraMap L K)) →
  IsCompositum (algebraMap L L₁) (algebraMap L K) (algebraMap L₁ K₁) (algebraMap K K₁) →
  Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K₃)
    (IsScalarTower.toAlgHom L L₃ K₃)) →
  IntermediateField.adjoin L₃ (Set.range (algebraMap K K₃)) = ⊤ →
  IsAbovePlace w w₁ → IsAbovePlace w w₃ →
  ∃ (L₄ mvPolynomialInProof_61 : Type) (_ : Field L₄) (_ : NumberField L₄) (_ : Field mvPolynomialInProof_61)
    (_ : Algebra L L₄) (_ : Algebra L₁ L₄) (_ : Algebra L₃ L₄)
    (_ : Algebra L₄ mvPolynomialInProof_61) (_ : Algebra K mvPolynomialInProof_61) (_ : Algebra K₁ mvPolynomialInProof_61) (_ : Algebra K₃ mvPolynomialInProof_61) (_ : Algebra L₁ mvPolynomialInProof_61)
    (_ : Algebra L₃ mvPolynomialInProof_61)
    (_ : IsScalarTower L L₁ L₄) (_ : IsScalarTower L L₃ L₄)
    (_ : IsScalarTower L₁ L₄ mvPolynomialInProof_61) (_ : IsScalarTower L₁ K₁ mvPolynomialInProof_61) (_ : IsScalarTower K K₁ mvPolynomialInProof_61)
    (_ : IsScalarTower L₃ L₄ mvPolynomialInProof_61) (_ : IsScalarTower L₃ K₃ mvPolynomialInProof_61) (_ : IsScalarTower K K₃ mvPolynomialInProof_61)
    (w₄ : HeightOneSpectrum (𝓞 L₄)),
    IsAbovePlace w₁ w₄ ∧ IsAbovePlace w₃ w₄ ∧
    IsCompositum (algebraMap L L₄) (algebraMap L K) (algebraMap L₄ mvPolynomialInProof_61) (algebraMap K mvPolynomialInProof_61) ∧
    IsCompositum (algebraMap L₁ L₄) (algebraMap L₁ K₁) (algebraMap L₄ mvPolynomialInProof_61) (algebraMap K₁ mvPolynomialInProof_61)

def NumberFieldFractionalIdealCondition_7 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (ω : ⋀[K]^g Ω[K⁄L]) (I : FractionalIdeal (𝓞 L)⁰ L), I ≠ 0 → (I : Set L) = smoothMultipliers L (𝓞 L) ω →
  ∀ w : HeightOneSpectrum (𝓞 L), ∃ O : Subalgebra (𝓞 L) K, IsSmoothPlace L O ∧
    (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) ∧
    ∀ c : L, c ≠ 0 → RegularOn L O (algebraMap L K c • ω) → FractionalIdeal.count L w I ≤ placeOrder w c

def ValuationSubringKaehlerCondition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ)
  (O : ValuationSubring K) (T : Fin g → K),
  (∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
    KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)) →
  (∀ y : K, y ≠ 0 → ∃ c : L, algebraMap L K c ≠ 0 ∧ y / algebraMap L K c ∈ O ∧ algebraMap L K c / y ∈ O) →
  ∀ (c : K) (ω : ⋀[K]^g Ω[K⁄L]), InLogLattice O c ω →
    ∃ a ∈ O, ω = c • a • exteriorPower.ιMulti K g (fun i => KaehlerDifferential.D L K (T i))

end Arithmetic.AbelianHeights.Neron.ArithmeticAbelianHeightsCondition_12
