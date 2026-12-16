import P.BombieriLangHeights.ExplicitHeights.AllDegreesForm2
import P.EffectiveVojtaInequality.HeightBounds.ExplicitInequalities
import P.BombieriLangHeights.ExplicitHeights.Tangent

namespace Arithmetic.ExplicitHeights
def ackValuationIdentity (g : ℕ) : ℕ := ack 12 (g + 5)
def valuationIdentityLift (n : ℕ) : ℕ := n * TangentFormHeights.valuationIdentity_5 ackValuationIdentity n
def liftArithmetic (n d : ℕ) : ℕ := n * TangentFormHeights.lift ackValuationIdentity (fun g d => ackValuationIdentity (g + d)) n d
end Arithmetic.ExplicitHeights

noncomputable section
namespace Arithmetic.ExplicitHeights
open NumberField Height MvPolynomial Module AmpleCotangent

def NumberFieldMvPolynomialCondition_126 (c : ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) (𝒟 : Set ℕ) : Prop :=
  ∀ (n r : ℕ) (k ι : Type) [Field k] [NumberField k] [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (g : MvPolynomial (Fin (r + 1)) k) (s : MvPolynomialPosHomogeneousTrueData ρ), s.TangentAevalCondition g → Fintype.card ι ≤ n → r + 1 ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → 2 * s.m + s.M ≤ n →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), finrank ℚ F ∈ 𝒟 →
      (∀ i, aeval z (ρ i) = 0) → aeval z g ≠ 0 →
        logHeight z ≤ A n * (finrank k F * (TangentFormHeights.coeffHeightImpl ρ + c * TangentFormHeights.coeffHeightImpl fun p : Fin s.N × Fin (r + 1) =>
          s.σ p.1 p.2) + finrank ℚ F) + B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def UnivCondition_2 : Prop := ∀ rangeMemNonunits 𝒟 A B C,
  (TangentFormHeights.NumberFieldMvPolynomialCondition_20 rangeMemNonunits 𝒟 A B C → NumberFieldMvPolynomialCondition_126 1 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟) ∧
  (FinSuccEquivTrueTheory.NumberFieldFinrankCondition_5 rangeMemNonunits 𝒟 A B C → NumberFieldMvPolynomialCondition_126 0 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟)
def UnivCondition_8 : Prop := ∀ c A B C, NumberFieldMvPolynomialCondition_126 c A B C Set.univ → NumberFieldMvPolynomialCondition_86

def ComputableLiftArithmeticCondition : Prop := Computable valuationIdentityLift ∧ Computable₂ liftArithmetic ∧
  NumberFieldMvPolynomialCondition_126 1 valuationIdentityLift liftArithmetic liftArithmetic Set.univ

theorem liftArithmeticUniv (of : UnivCondition_2) (named : TangentFormHeights.ExplicitInequalitiesImpl) (bound : TangentFormHeights.UnivCondition_4)
    (h : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 ackValuationIdentity fun g d => ackValuationIdentity (g + d)) :
    NumberFieldMvPolynomialCondition_126 1 valuationIdentityLift liftArithmetic liftArithmetic Set.univ :=
  (of _ _ _ _ _).1 (named _ _ _ _ _ (bound _ _ h)).1

end Arithmetic.ExplicitHeights
