import P.PureShimuraBounds.PolydiscPointCounting.RelativeForm

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura Matrix

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)

def IsLeastCondition (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  IsLeast {U | (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ J ∈ existsSurjectiveMapRingHom L J₀ U} U

def Over (K : IntermediateField ℚ ℂ) (J : Fin n → ℝ) : Prop :=
  J ∈ hermitianDomain L J₀ ∧ ∀ x ∈ cone L J₀ θ {J}, ∀ i j, x i / x j ∈ K

def ComputableNumberFieldCondition_3 (M : ℕ) (ζ : ℂ) (κ : ℕ) : Prop :=
  ∀ D K, FinitelyGeneratedOfDegree D K → ζ ∈ K → ∀ J, Over L J₀ θ K J →
    (∃ γ ∈ congruenceSubgroup L J₀ M, ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, |a i| ≤ (κ * D) ^ κ) ∧
      IsLeastCondition L J₀ (Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)) (arithmeticAction γ J)) ∧
    ∀ U (φ : Matrix (Fin n) (Fin n) ℚ), IsLeastCondition L J₀ U J → (∀ x ∈ U, ∀ y ∈ U, φ *ᵥ (ad L ℚ x *ᵥ y) = ad L ℚ (φ *ᵥ x) *ᵥ (φ *ᵥ y)) →
      Over L J₀ θ K (φ.map (Rat.cast : ℚ → ℝ) *ᵥ J) → ∃ N : ℕ, 0 < N ∧ N ≤ (κ * D) ^ κ ∧ ∀ a : Fin n → ℤ,
        (fun i => (a i : ℚ)) ∈ U → ∃ b : Fin n → ℤ, ((N : ℚ) • φ *ᵥ fun i => (a i : ℚ)) = fun i => (b i : ℚ)

def GroundNumberFieldCondition : Prop := ForAllData fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ,
  ModelInProof L J₀ θ M (ackermannBound s) ζ ∧ ComputableNumberFieldCondition_3 L J₀ θ M ζ (ackermannBound s)

end PureShimuraBounds
