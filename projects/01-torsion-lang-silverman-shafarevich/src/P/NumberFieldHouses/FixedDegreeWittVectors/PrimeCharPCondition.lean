import P.FixedDegreeWittMethod.WittCoordinateIdeals.AbcRelativeFixedDegreeCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector maximalIdealIdentity)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

def SubmoduleLenCondition_3 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, G a ⊆ 𝒪 ∧ ∀ f, G a ⊆ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → SubmoduleLenCondition 𝒪 𝓡 𝓕 len

def PrimeCharPCondition_54 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K σ ν : Type) [Field K] [CharP K p] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ θ' k k' : ℕ) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)),
  θ' ≤ θ → k ≤ k' → AevalIdentityMatrixDependent_2 p m ρ θ k Q → AevalIdentityMatrixDependent_2 p m ρ θ' k' Q

def PrimeShiftCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι : Type) [Field K] [CommRing S] [Algebra K S]
  [Fintype ι] [DecidableEq ι] (x : Pt p ι S) (Q : MatrixCoeffCarrier K (m + 1) ι), filterInProof_3 p m x 1 Q = shift p m x Q

def PrimeCharPCondition_5 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_19 → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ] (Q : MatrixCoeffCarrier K (m + 1) ι) (x : Pt p ι S)
  (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (𝔅 : Submodule K S), 2 * m + 2 ≤ Γ → (∀ i k, OfEquivEquivCondition p K (m + 1) w c (a i k)) →
  (∀ i k, i ∉ A → k ∈ A → a i k = 0) →
  (∀ I : ProjectiveVarietiesCondition fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, mapDomainEqDegree p I i < d →
    (filterInProof_3 p m x ν Q).coeff I ∈ 𝔅) →
  ∀ I : ProjectiveVarietiesCondition fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, mapDomainEqDegree p I i < d →
    (filterInProof_3 p m x (ν * a) Q).coeff I ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w (c * θ : ℕ)

end Arithmetic.FixedDegree
