import P.PureShimuraVarieties.LieLattices.LieLattice

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def submoduleInProof_452 (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))

def SubMatrixLowRelEqCases (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  J ∈ hermitianDomain L J₀ ∧ (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ ∀ x ∈ U, (ad L ℝ J *ᵥ fun i => (x i : ℝ)) ∈ submoduleInProof_452 U

def matrixEqCard (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ γ ∈ Γ, ∃ y' ∈ hermitianDomain L J₀, y' - J ∈ submoduleInProof_452 U ∧ y = arithmeticAction γ y'}

def IsLeastCondition_2 (S : Set (Fin n → ℝ)) : Prop := ∃ U J, SubMatrixLowRelEqCases L J₀ U J ∧ S = matrixEqCard L J₀ Γ U J

def sInfDim_2 (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, IsLeastCondition_2 L J₀ Γ S ∧ W ⊆ S ∧ dim L J₀ Γ S = m} : ℕ) - (dim L J₀ Γ W : ℤ)

def ClosedConditionCondition_5 (V W : Set (Fin n → ℝ)) : Prop :=
  Subvariety L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', Subvariety L J₀ Γ W' → W ⊂ W' → W' ⊆ V → sInfDim_2 L J₀ Γ W < sInfDim_2 L J₀ Γ W'

def ClosedConditionDimCondition_4 : Prop :=
  (∀ U J, SubMatrixLowRelEqCases L J₀ U J → Subvariety L J₀ Γ (matrixEqCard L J₀ Γ U J) ∧ dim L J₀ Γ (matrixEqCard L J₀ Γ U J) =
    Module.finrank ℝ ↥(submoduleInProof_452 U ⊓ LinearMap.range (ad L ℝ J).mulVecLin) / 2) ∧
  ∀ W, Subvariety L J₀ Γ W → ∃ S, IsLeast {S | IsLeastCondition_2 L J₀ Γ S ∧ W ⊆ S} S

def MvPolynomialMetricCondition_2 {κ : Type} (a : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (a + 1) → κ, ∃ P : MvPolynomial (Fin (a + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, MvPolynomial.eval (fun i => f t (j i)) P = 0

def FrameDifferentiableOnCondition : Prop :=
  ∀ (y : ℂ → Fin n → ℝ) (B : ℂ → FrameMatrix L J₀), DifferentiableOn ℂ B (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0 : ℂ) 1, IsFrame L J₀ (y t) (B t)) → (∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0) →
    ∃ S, IsLeastCondition_2 L J₀ Γ S ∧ y '' Metric.ball 0 1 ⊆ S ∧ ∀ V a, Subvariety L J₀ Γ V → y '' Metric.ball 0 1 ⊆ V →
      MvPolynomialMetricCondition_2 a (fun t (p : Fin n × Fin (complexDimension L J₀)) => B t p.1 p.2) → dim L J₀ Γ S < a + dim L J₀ Γ V

def ClosedConditionSubmoduleCondition_4 : Prop :=
  ∀ V, Subvariety L J₀ Γ V → ∃ 𝒰 : Set (Submodule ℚ (Fin n → ℚ)), 𝒰.Finite ∧ ∀ W, ClosedConditionCondition_5 L J₀ Γ V W →
    ∃ U ∈ 𝒰, ∃ J, SubMatrixLowRelEqCases L J₀ U J ∧ IsLeast {S | IsLeastCondition_2 L J₀ Γ S ∧ W ⊆ S} (matrixEqCard L J₀ Γ U J)

def SubComapBoundInfLeDepData : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ pts L → DimCondition L J₀ Γ →
    WellDefined L J₀ Γ ∧ ClosedConditionDimCondition_4 L J₀ Γ ∧ FrameDifferentiableOnCondition L J₀ Γ ∧ ClosedConditionSubmoduleCondition_4 L J₀ Γ

end PureShimura
