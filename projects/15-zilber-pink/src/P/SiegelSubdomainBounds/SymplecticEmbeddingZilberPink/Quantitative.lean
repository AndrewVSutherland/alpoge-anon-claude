import P.PureShimuraVarieties.LieLattices.Closed
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.Closed

set_option autoImplicit false
noncomputable section
namespace SubdomainZilberPink
open Matrix Complex SubdomainZilberPink.ColIdentityBallData
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid arithmeticActionImpl den OfRealFromRowsCondition submoduleInProof_81 existsSurjectiveMapRingHom)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def inrBound {A G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}

variable {g : ℕ}

def OpensDifferentiableAtToMulData (D : Set (Pt g)) (f : Pt g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ D}

def matrixInProof_2 (𝔥 : LieSubalgebra ℚ (matrixSymplecticGroup g ℚ)) (u : matrixSymplecticGroup g ℝ) : Prop :=
  ∀ A ∈ 𝔥, ∃ B ∈ 𝔥, u * A.map (Rat.cast : ℚ → ℝ) = B.map (Rat.cast : ℚ → ℝ) * u

section
variable (𝔥 : LieSubalgebra ℚ (matrixSymplecticGroup g ℚ)) {G : Type} [Group G] (a : G → Pt g → Pt g) (j : G → Pt g → ℂ) (w : ℕ)

def InlCondition (γ : G) (δ : submoduleAddSubmonoid g) : Prop := ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, a γ τ = arithmeticActionImpl δ.1 τ ∧ j γ τ = (den δ.1 τ).det ^ w

structure BaseRedAlgebraMapOnFunData : Prop where
  sp : ∀ A ∈ 𝔥, Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0
  ne : (existsSurjectiveMapRingHom 𝔥).Nonempty
  pos : 0 < w
  mul : ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, a 1 τ = τ ∧ ∀ γ, a γ τ ∈ existsSurjectiveMapRingHom 𝔥 ∧
    ∀ δ, a (δ * γ) τ = a δ (a γ τ) ∧ j (δ * γ) τ = j δ (a γ τ) * j γ τ
  differentiableAtGtTop : ∀ γ, OpensDifferentiableAtToMulData (existsSurjectiveMapRingHom 𝔥) (j γ) ∧ ∀ p q, OpensDifferentiableAtToMulData (existsSurjectiveMapRingHom 𝔥) fun τ => a γ τ p q
  rat : ∀ γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (ψ : matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ),
    (∀ A : 𝔥, ψ (A.1.map (Rat.cast : ℚ → ℝ)) = (φ A).1.map (Rat.cast : ℚ → ℝ)) ∧
      ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ∀ Y, OfRealFromRowsCondition τ Y → OfRealFromRowsCondition (a γ τ) (ψ Y)
  aevalIdentity : ∀ γ, ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ‖j γ τ‖ ^ 2 * ((a γ τ).map im).det ^ w = (τ.map im).det ^ w
  arith : ∃ (G₀ : Subgroup G) (N : ℕ), G₀.Normal ∧ G₀.FiniteIndex ∧ 0 < N ∧ (∀ γ ∈ G₀, ∃ δ, InlCondition 𝔥 a j w γ δ) ∧
    ∀ δ : submoduleAddSubmonoid g, (∀ p q, (N : ℤ) ∣ (δ.1 - 1) p q) → matrixInProof_2 𝔥 (δ.1.map (Int.cast : ℤ → ℝ)) → ∃ γ ∈ G₀, InlCondition 𝔥 a j w γ δ

structure IsFormImpl (Γ : Subgroup G) (k : ℕ) (f : Pt g → ℂ) : Prop where
  holo : OpensDifferentiableAtToMulData (existsSurjectiveMapRingHom 𝔥) f
  inv : ∀ γ ∈ Γ, ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, f (a γ τ) = j γ τ ^ k * f τ
  matrixEqFinitePlace : ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ∀ Y, OfRealFromRowsCondition τ Y →
    ‖f τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C * (1 + (Yᵀ * Y).trace) ^ n

def formsImpl (Γ : Subgroup G) : Set (Pt g → ℂ) := {f | ∃ k, IsFormImpl 𝔥 a j w Γ k f}

def ArithmeticActionCondition (Γ : Subgroup G) (S : Set (Pt g)) : Prop := ∃ 𝔨 ≤ 𝔥, (existsSurjectiveMapRingHom 𝔨).Nonempty ∧ S = inrBound a Γ (existsSurjectiveMapRingHom 𝔨)

end

def QuantitativeImpl : Prop := ∀ (g : ℕ) (𝔥 : LieSubalgebra ℚ (matrixSymplecticGroup g ℚ)) (G : Type) [Group G] (a : G → Pt g → Pt g)
  (j : G → Pt g → ℂ) (w : ℕ), BaseRedAlgebraMapOnFunData 𝔥 a j w → ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ∀ Y, OfRealFromRowsCondition τ Y →
    ZilberPinkHolds (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w ⊤) (ArithmeticActionCondition 𝔥 a ⊤) (fun p q => ∃ γ, q = a γ p)
      (Module.finrank ℝ ↥(submoduleInProof_81 (𝔥 : Set (matrixSymplecticGroup g ℚ)) ⊓
        LinearMap.ker (LinearMap.mulLeft ℝ Y + LinearMap.mulRight ℝ Y)) / 2)

def ofRealToBlocks (u : matrixSymplecticGroup g ℝ) (τ : Pt g) : Pt g := (u.map ofReal).toBlocks₂₁ * τ + (u.map ofReal).toBlocks₂₂
def elimPos_3 (u : matrixSymplecticGroup g ℝ) (τ : Pt g) : Pt g := ((u.map ofReal).toBlocks₁₁ * τ + (u.map ofReal).toBlocks₁₂) * (ofRealToBlocks u τ)⁻¹

def LieSubalgebraSubgroupCondition : Prop := ∀ (g : ℕ) (𝔥 : LieSubalgebra ℚ (matrixSymplecticGroup g ℚ)) (Γ : Subgroup (symplecticGroup (Fin g) ℝ)),
  (∀ A ∈ 𝔥, Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0) → (existsSurjectiveMapRingHom 𝔥).Nonempty → (∀ u ∈ Γ, matrixInProof_2 𝔥 u.1) →
  (∃ F : Finset Γ, ∀ u : Γ, ∃ v ∈ F, ∃ δ : submoduleAddSubmonoid g, (u * v⁻¹).1.1 = δ.1.map (Int.cast : ℤ → ℝ)) →
  (∃ N : ℕ, 0 < N ∧ ∀ δ : submoduleAddSubmonoid g, (∀ p q, (N : ℤ) ∣ (δ.1 - 1) p q) → matrixInProof_2 𝔥 (δ.1.map (Int.cast : ℤ → ℝ)) →
    ∃ u : Γ, u.1.1 = δ.1.map (Int.cast : ℤ → ℝ)) →
  BaseRedAlgebraMapOnFunData 𝔥 (fun u : Γ => elimPos_3 u.1.1) (fun u τ => (ofRealToBlocks u.1.1 τ).det) 1

def SubgroupFormsCondition : Prop := QuantitativeImpl ∧ LieSubalgebraSubgroupCondition

end SubdomainZilberPink
