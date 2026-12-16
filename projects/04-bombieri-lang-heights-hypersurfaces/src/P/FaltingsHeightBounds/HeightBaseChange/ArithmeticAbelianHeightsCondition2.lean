module
public import P.FaltingsHeightBounds.HeightBaseChange.SectionsAlgebra

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open CategoryTheory AlgebraicGeometry Filter Topology

def IsOpenDifferentiableOnCondition_6 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) (z : Fin n → ℂ), IsOpen V → z ∈ V →
    DifferentiableOn ℂ f V → HasStrictFDerivAt f (fderiv ℂ f z) z

def AbelianVarietyToOverCondition_4 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W → ∀ z₀ : Fin A.dim → ℂ,
      (∀ᶠ z in 𝓝 z₀, ⊤ ≤ (Additive.toMul (A.levelMapImpl u N M z)).left ⁻¹ᵁ W) →
      ∀ v : Fin A.dim → ℂ, v ≠ 0 → ∃ s : Γ(A.toOver.left, W),
        fderiv ℂ (fun z =>
          AbelianVariety.sectionValue (Additive.toMul (A.levelMapImpl u N M z)).left W s) z₀ v ≠ 0

def ArithmeticAbelianHeightsCondition_190 : Prop :=
  IsOpenDifferentiableOnCondition_6 → AbelianVarietyToOverCondition_4 → AbelianVarietyToOverCondition_8

end Arithmetic.AbelianHeights
