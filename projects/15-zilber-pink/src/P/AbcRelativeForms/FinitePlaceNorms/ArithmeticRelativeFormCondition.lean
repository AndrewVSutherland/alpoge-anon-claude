import P.AbcRelativeForms.TowerExponentBounds.MaxFieldWideLeafData
import P.EffectiveVojtaInequality.DegreeOneCharPStep.Hcover

noncomputable section
namespace Arithmetic.RelativeForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht)
open Arithmetic.V.DegreeOneTransfer (specialize MvPolynomialDenCondition MvPolynomialIsHomogeneousCondition_5 LeadInlCarrier InrInlCarrier XIdentityGetCondition)
open Arithmetic.V.EffectiveForm (Bounded NumberFieldQuotOfSizeCondition)
open Fintype (card)

def EffectiveFormCondition_2 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), MatrixTranslateIsSymmPhaseCases a G G' → ∀ s n k c N : ℕ, n ≤ a → k ≤ s → c ≤ s →
  N ≤ G (EffectiveForm.ModelProximityRelations.EffectiveFormLiftCondition.hcoverInProof G (s + a) + (s + a) + n * k) →
  G (G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) + 8 * (s + a + 1) ^ 2) +
    (c + 3 + (4 * N + 1) * s + 1) ≤ G' s

def IdealMvPolynomialCondition_39 : Prop := NumberFieldLogFinrankCondition → NumberFieldAbcStatementCondition →
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e k' K B B' N : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ)
    (num : InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ) (δ C H r ρ ρ' : ℝ),
  XIdentityGetCondition 𝒜 (n * k) e den cof num →
  (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, AevalCondition_2 I c → SubfieldMvPolynomialCondition 𝒜 p n k e c) →
  (Nonempty φ → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)), (∀ g, c' (some g) = c' none * c g) → SubfieldMvPolynomialCondition 𝒜 p n k e c →
    ∀ (τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ K, MvPolynomialDenCondition p _ n (specialize c' den) (fun l => specialize c' (num l)) LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'') →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), cfInProof_2 F ≤ J → (∀ f i, ht (z f i) ≤ H * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ H * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n' : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (measureInProof_22 ν₁ : ℝ),
      (∀ f s, n' f s ≠ 0 ∧ varLocalHeight (n' f s) ≤ measureInProof_22 ∧ ∀ i, (w f s i : F) = n' f s * z f i ∧ varLocalHeight (w f s i) ≤ measureInProof_22) ∧
      (∀ f, varLocalHeight (y f) ≤ ν₁ ∧ varLocalHeight (g f) ≤ N * J) ∧ measureInProof_22 ≤ N * J ∧ ν₁ ≤ N * J ∧ U ≠ 0 ∧ varLocalHeight U ≤ N * J ∧ M ≠ 0 ∧
      varLocalHeight M ≤ N * cfInProof_2 F ∧ varLocalHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n' f true ^ (n * k) / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n' f true ^ (n * k) / β f =
        U * (∑ f, (g f : F) * n' f false ^ (n * k) / β f + μ * ∑ f, (y f : F) * n' f true ^ (n * k) / β f) ∧
      ν₁ + (n * k : ℕ) * measureInProof_22 + infinitePlaceMult_2 β a b / finrank ℚ F ≤ normFinrank U + N * cfInProof_2 F) →
  (∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : Option γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolynomialMonData den num k' B ρ' J c z τ M → 0 ≤ γ' → (γ' + 1 / k') * J ≤ normFinrank (z (.inl (.inr (.inr 0)))) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), k' < p → IsUnit (s M) →
      MvPolynomialDenCondition p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0))
        τ γ' e k') →
    MvPolynomialIsHomogeneousCondition_5 e (r * J) fun i => z (.inl (LeadInlCarrier.isOfFinOrderEqValuationIdentity i))) →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F), 1 ≤ J →
    (∀ g, ht (c g) ≤ J) → (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J →
    (∀ f i, ht (evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D) ≤ H * J) ∧
      ∀ f, ht (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) ≤ H * J) →
  0 < B' → B ≤ B' → K ≤ k' → k + 1 ≤ k' → N ≤ k' → (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' → card γ + 2 ≤ k' → 2 ≤ k' * δ →
  0 < ρ → ρ ≤ 1 → (card γ + 2) * ρ ≤ ρ' → 4 * N * ρ ≤ δ →
  ExplicitInequalitiesImpl.NumberFieldInfinitePlaceCondition_3 𝒜 I e B' δ C r ρ

def ArithmeticRelativeFormCondition_15 : Prop := EffectiveFormCondition_2 → IdealMvPolynomialCondition_39 → ExplicitInequalitiesEffectiveForm

theorem partsLevels (levels : EffectiveFormCondition_2) (conclusion : IdealMvPolynomialCondition_39)
    (parts : ArithmeticRelativeFormCondition_15) : ExplicitInequalitiesEffectiveForm :=
  parts levels conclusion

end Arithmetic.RelativeForm
