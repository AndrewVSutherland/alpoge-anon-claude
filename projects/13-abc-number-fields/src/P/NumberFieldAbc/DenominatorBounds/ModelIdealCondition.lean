import P.NumberFieldAbc.DenominatorBounds.EffectiveFormLiftCondition
import P.NumberFieldAbc.HasseDerivatives.HasseDerivPsum
import P.NumberFieldAbc.DenominatorBounds.PrimeWittVectorCondition

section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField Module AbcStatement Arithmetic.V.UniformlyEncardCondition Arithmetic.V.FinitePlaceCoreTheory
  Arithmetic.V.WittTaylorExpansion
open Arithmetic.WittVectorMethod.Core (ModelInProof rowInProof)
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier BallEtaleSizedIteratesData)
open Arithmetic.WittVectorMethod.BlowupSubstitution (GenFrRootJacData)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def MvPolynomialBoundedDegreeCondition_5 : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, Bounded (G (N + E)) τ ∧
    MvPolynomialAevalCondition_6 E τ

def MvPolynomialNatDegreeCondition : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ)
    (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → BoundedDegreeCondition_2 g 𝒜 → Bounded g τ →
    ∃ ℬ, BoundedDegreeCondition_2 (G g) ℬ ∧ ElimInrCondition 𝒜 M τ ℬ

def IdealMvPolynomialCondition_9 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.CharZeroMvPolynomialCondition_2 I → MvPolynomialAevalCondition_6 E τ → ElimInrCondition 𝒜 M τ ℬ →
    NumberFieldInfinitePlaceCondition_3 ℬ I d e δ C r ρ → NumberFieldInfinitePlaceCondition_3 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def ModelIdealCondition : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : ModelInProof γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I → CardBoundedDegreeCondition g 𝓜 →
      ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → AevalCondition_2 I c → ∃ ρ :
        Pt p Φ (idealMvPowerSeries (MatrixCoeffCarrier K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J,
          ((ρ f).coeff j).coeff J ∈ submoduleDep p _ K 1 (N * asIdealEqP p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A)
          (v : Pt p Φ A),
        IsPointInProof 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : ProjectiveVarietiesCondition fun _ : Fin s => n, t ≤ asIdealEqP p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (carrierInProof : WittVector p A) (v' : Pt p Φ A),
          IsPointInProof 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) carrierInProof v' ∧ ∀ f,
              rowInProof n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x =>
                (ε x.1.1).coeff x.1.2) (ρ f)))

end Arithmetic.V.EffectiveForm.ModelProximityRelations
