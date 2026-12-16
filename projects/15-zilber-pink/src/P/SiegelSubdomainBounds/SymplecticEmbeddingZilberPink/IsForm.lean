import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.Closed

set_option autoImplicit false
noncomputable section
namespace SubdomainZilberPink.ColIdentityBallData
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (X : Set (Fin m → ℂ)) (Γ : Subgroup (GL (Fin m) ℤ))

def singleIdentity_8 (z w : Fin m → ℂ) : ℂ := z ⬝ᵥ Q.map (Int.cast : ℤ → ℂ) *ᵥ w

def ArithmeticActionOrderOfCondition : Prop := ∃ (P : Matrix (Fin m) (Fin m) ℚ) (d : Fin m → ℚ), P.det ≠ 0 ∧
  Pᵀ * Q.map (Int.cast : ℤ → ℚ) * P = diagonal d ∧ ∀ i, if i.1 < 2 then d i < 0 else 0 < d i

def coneImpl : Set (Fin m → ℂ) := {z | singleIdentity_8 Q z z = 0 ∧ (singleIdentity_8 Q z (star z)).re < 0}

def valuationStrictBound (γ : GL (Fin m) ℤ) (z : Fin m → ℂ) : Fin m → ℂ := γ.1.map (Int.cast : ℤ → ℂ) *ᵥ z

def RelEvalCondition (γ : GL (Fin m) ℤ) : Prop := γ.1ᵀ * Q * γ.1 = Q ∧ valuationStrictBound γ '' X = X

def DimCondition : Prop :=
  (∀ γ ∈ Γ, RelEvalCondition Q X γ) ∧ ∃ F : Finset (GL (Fin m) ℤ), ∀ γ, RelEvalCondition Q X γ → ∃ γ' ∈ F, γ'⁻¹ * γ ∈ Γ

def ToBlocksCondition : Prop :=
  (∀ γ ∈ Γ, RelEvalCondition Q X γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ, RelEvalCondition Q X γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

structure IsFormImpl (k : ℕ) (F : (Fin m → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ F X
  hom : ∀ t : ℂ, t ≠ 0 → ∀ z ∈ X, t ^ k * F (t • z) = F z
  inv : ∀ γ ∈ Γ, ∀ z ∈ X, F (valuationStrictBound γ z) = F z
  rankLePow : ∃ (C : ℝ) (N : ℕ), ∀ z ∈ X, singleIdentity_8 Q z (star z) = -1 → ‖F z‖ ≤ C * ‖z‖ ^ N

def formsImpl : Set ((Fin m → ℂ) → ℂ) := {F | ∃ k, IsFormImpl Q X Γ k F}

def OfRealSingleIdentityCondition (z : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  A.map ofReal *ᵥ z = I • z ∧ ∀ v : Fin m → ℝ, singleIdentity_8 Q z (fun i => v i) = 0 → A *ᵥ v = 0

def existsSurjectiveMapRingHom (𝔨 : LieSubalgebra ℚ (Matrix (Fin m) (Fin m) ℚ)) : Set (Fin m → ℂ) :=
  {z ∈ X | ∃ A ∈ Submodule.span ℝ ((fun A : Matrix (Fin m) (Fin m) ℚ => A.map (Rat.cast : ℚ → ℝ)) ''
    (𝔨 : Set (Matrix (Fin m) (Fin m) ℚ))), OfRealSingleIdentityCondition Q z A}

def Eqv (z z' : Fin m → ℂ) : Prop := ∃ γ ∈ Γ, ∃ t : ℂ, t ≠ 0 ∧ z' = t • valuationStrictBound γ z

def ArithmeticActionCondition (S : Set (Fin m → ℂ)) : Prop :=
  ∃ 𝔨, (existsSurjectiveMapRingHom Q X 𝔨).Nonempty ∧ S = isGaloisLeFinrank (Eqv Γ) (existsSurjectiveMapRingHom Q X 𝔨)

def SubgroupFormsCondition : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ), ArithmeticActionOrderOfCondition Q → ∀ z₀ ∈ coneImpl Q, ∀ X, X = connectedComponentIn (coneImpl Q) z₀ →
    ∀ Γ, DimCondition Q X Γ → ZilberPinkHolds X (formsImpl Q X Γ) (ArithmeticActionCondition Q X Γ) (Eqv Γ) n

def MatrixConeCondition : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ), ArithmeticActionOrderOfCondition Q → ∀ z₀ ∈ coneImpl Q, ∀ X, X = connectedComponentIn (coneImpl Q) z₀ →
    ∀ Γ, ToBlocksCondition Q X Γ → ZilberPinkHolds X (formsImpl Q X Γ) (ArithmeticActionCondition Q X Γ) (Eqv Γ) n

end SubdomainZilberPink.ColIdentityBallData
