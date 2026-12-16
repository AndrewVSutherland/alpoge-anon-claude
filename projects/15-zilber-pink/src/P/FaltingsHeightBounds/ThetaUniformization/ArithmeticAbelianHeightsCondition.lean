module
public import P.FaltingsHeightBounds.ThetaUniformization.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open CategoryTheory AlgebraicGeometry

def AbelianVarietyToOverCondition_10 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W →
    ∀ (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (∀ z ∈ V, ⊤ ≤ (Additive.toMul (A.levelMapImpl u N M z)).left ⁻¹ᵁ W) →
    ∀ (n : ℕ) (c : Fin n → ℂ) (s : Fin n → Γ(A.toOver.left, W)),
      LinearIndependent F (fun k => (A.toOver.left.germToFunctionField W).hom (s k)) →
      (∀ z ∈ V, ∑ k, c k *
        AbelianVariety.sectionValue (Additive.toMul (A.levelMapImpl u N M z)).left W (s k) = 0) →
      ∀ k, c k = 0

def ArithmeticAbelianHeightsCondition_119 : Prop :=
  AbelianVarietyToOverCondition_10 → AbelianVarietyToOverCondition_3

end Arithmetic.AbelianHeights
