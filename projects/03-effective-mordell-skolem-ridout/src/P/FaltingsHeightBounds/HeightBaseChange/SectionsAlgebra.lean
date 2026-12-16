module
public import P.FaltingsHeightBounds.ThetaUniformization.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct

namespace AbelianVariety

variable {F : Type} [Field F]

@[instance_reducible] def sectionsAlgebra (A : AbelianVariety F) (W : A.toOver.left.Opens) :
    Algebra F Γ(A.toOver.left, W) :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.presheaf.map (homOfLE le_top).op).hom.toAlgebra

end AbelianVariety

def AbelianVarietyToOverCondition_6 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.sectionsAlgebra W
      IsDomain (ℂ ⊗[F] Γ(A.toOver.left, W))

def AbelianVarietyTrdegCondition : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F), Algebra.trdeg F A.functionField ≤ A.dim

def AbelianVarietyToOverCondition_15 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.sectionsAlgebra W
      Algebra.trdeg ℂ (ℂ ⊗[F] Γ(A.toOver.left, W)) ≤ A.dim

def AbelianVarietyToOverCondition_8 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W → ∀ z₀ : Fin A.dim → ℂ,
      (∀ᶠ z in 𝓝 z₀, ⊤ ≤ (Additive.toMul (A.levelMapImpl u N M z)).left ⁻¹ᵁ W) →
      ∃ (s : Fin A.dim → Γ(A.toOver.left, W)) (L : (Fin A.dim → ℂ) ≃L[ℂ] (Fin A.dim → ℂ)),
        HasStrictFDerivAt (fun z i =>
          AbelianVariety.sectionValue (Additive.toMul (A.levelMapImpl u N M z)).left W (s i))
          (L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ)) z₀

def AbelianVarietyCondition_3 : Prop :=
  AbelianVarietyToOverCondition_6 → AbelianVarietyTrdegCondition → AbelianVarietyToOverCondition_15

def AbelianVarietyCondition_6 : Prop :=
  AbelianVarietyToOverCondition_6 → AbelianVarietyToOverCondition_15 → AbelianVarietyToOverCondition_8 → AbelianVarietyToOverCondition_10

end Arithmetic.AbelianHeights
