module
public import P.ArithmeticVariants.GrowthSteps.Regular

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence
open MvPolynomial AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def NumberFieldPolynomialCondition_17 : Prop := ∀ (γ : Type) [Fintype γ] (s g : ℕ) (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (c : γ → ℚ) (H : ℝ) (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K) (t : Fin s → ℚ) (ϑ : ℚ),
  card γ ≤ g → W.Monic → NatDegreeBoundedDegreeCondition g W → NatDegreeBoundedDegreeCondition g f → 1 ≤ H → (∀ k, ht (c k) ≤ H) →
  AlgebraicIndependent ℚ T → evalDerivation (algebraMap ℚ K ∘ c) T Θ W = 0 → MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap ℚ K ∘ c) T Θ W →
  evalDerivation (algebraMap ℚ K ∘ c) T Θ f ≠ 0 → evalDerivation c t ϑ W = 0 →
    MvPolynomialAevalCondition_2 (G g) (G g * H) t ∨ evalDerivation c t ϑ f ≠ 0

def MvPolynomialCharZeroCondition_2 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ)
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ)
  (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K), card σ + r ≤ a → 𝒮.CardNatAbsCondition ρ g → 1 ≤ H →
  (∀ k, ht (c k) ≤ H) → 𝒮.RegularImpl c t ϑ → AlgebraicIndependent ℚ T → evalDerivation (algebraMap ℚ K ∘ c) T Θ 𝒮.W = 0 →
  MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap ℚ K ∘ c) T Θ 𝒮.W → ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ)
    (t₀ : Fin s → E) (germInProof_16 : E) (h : ℝ), (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.RegularImpl (algebraMap ℚ E ∘ c) t₀ germInProof_16 →
    𝒮.ValuationIdentityElimCondition (algebraMap ℚ E ∘ c) t₀ germInProof_16 (fun b k => (z b k : E)) →
      MvPolynomialAevalCondition_2 (G g) (G g * (H + |h|)) t ∨ 𝒮.ValuationIdentityElimCondition c t ϑ fun b k => (z b k : ℚ)

def ArithmeticVariantsCondition_9 : Prop := ∀ a G, MonotoneCondition a G → PolynomialMvPolynomialCondition_3 G → NumberFieldQuotOfSizeCondition G → NumberFieldPolynomialCondition_17 G^[3]
def MonotoneConditionCondition_11 : Prop := ∀ a G, MonotoneCondition a G → NumberFieldPolynomialCondition_17 G^[3] → MvPolynomialCharZeroCondition_2 a G^[6]

end Arithmetic.Variants.Toolkit.ParameterDependence
