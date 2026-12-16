module
public import P.FaltingsHeightBounds.ThetaUniformization.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open CategoryTheory AlgebraicGeometry

def IsOpenDenseCondition : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℂ)) (k : (Fin n → ℂ) → ℂ), IsOpen S → Dense S →
    DifferentiableOn ℂ k S →
    (∀ z, ∃ r : ℝ, 0 < r ∧ ∃ a b : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ a (Metric.ball z r) ∧
      DifferentiableOn ℂ b (Metric.ball z r) ∧ (∃ w ∈ Metric.ball z r, b w ≠ 0) ∧
      ∀ w ∈ Metric.ball z r ∩ S, b w * k w = a w) →
    ∃ G H : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧ Differentiable ℂ H ∧ (∃ z, H z ≠ 0) ∧
      ∀ z ∈ S, H z * k z = G z

def AbelianVarietyToOverCondition_14 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
    N.det ≠ 0 →
    ∀ f : A.functionField, ∃ (W : A.toOver.left.Opens) (_ : Nonempty W) (s : Γ(A.toOver.left, W)),
      (A.toOver.left.germToFunctionField W).hom s = f ∧
      ∀ z, ∃ r : ℝ, 0 < r ∧ ∃ a b : (Fin A.dim → ℂ) → ℂ, DifferentiableOn ℂ a (Metric.ball z r) ∧
        DifferentiableOn ℂ b (Metric.ball z r) ∧ (∃ w ∈ Metric.ball z r, b w ≠ 0) ∧
        ∀ w ∈ Metric.ball z r, ⊤ ≤ (Additive.toMul (A.levelMapImpl u N M w)).left ⁻¹ᵁ W →
          b w * AbelianVariety.sectionValue (Additive.toMul (A.levelMapImpl u N M w)).left W s = a w

def ArithmeticAbelianHeightsCondition_250 : Prop := AbelianVarietyToOverCondition → AbelianVarietyToOverCondition_14

def ArithmeticAbelianHeightsCondition_211 : Prop :=
  AbelianVarietyToOverCondition → AbelianVarietyToOverCondition_14 → IsOpenDenseCondition →
    AbelianVarietyToOverCondition_11

end Arithmetic.AbelianHeights
