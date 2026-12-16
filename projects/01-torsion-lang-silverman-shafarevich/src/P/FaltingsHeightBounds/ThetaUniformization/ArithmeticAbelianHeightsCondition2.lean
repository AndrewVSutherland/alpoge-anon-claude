module
public import P.FaltingsHeightBounds.ThetaUniformization.LevelMap

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open CategoryTheory AlgebraicGeometry MvPolynomial

def AbelianVarietyToOverCondition : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens), Nonempty W → ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
      ∃ z ∈ V₀, ⊤ ≤ (Additive.toMul (A.levelMapImpl u N M z)).left ⁻¹ᵁ W

def AbelianVarietyToOverCondition_12 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
    N.det ≠ 0 →
    ∀ (f : A.functionField) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
        DifferentiableOn ℂ h V ∧ A.ToOverOpensCondition (A.levelMapImpl u N M) f h V

def ArithmeticAbelianHeightsCondition_203 : Prop := AbelianVarietyToOverCondition → AbelianVarietyToOverCondition_12

def AbelianVarietyToOverCondition_7 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
    N.det ≠ 0 →
    ∀ (f f' : A.functionField) (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V →
      V.Nonempty → A.ToOverOpensCondition (A.levelMapImpl u N M) f h V → A.ToOverOpensCondition (A.levelMapImpl u N M) f' h V →
      f = f'

def ArithmeticAbelianHeightsCondition_92 : Prop := AbelianVarietyToOverCondition → AbelianVarietyToOverCondition_7

def AbelianVarietyToOverCondition_9 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
    N.det ≠ 0 →
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.ToOverOpensCondition (A.levelMapImpl u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0

def AbelianVarietyToOverCondition_3 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
    N.det ≠ 0 →
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty → LinearIndependent F f →
      (∀ k, A.ToOverOpensCondition (A.levelMapImpl u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, c k = 0

def ArithmeticAbelianHeightsCondition_133 : Prop :=
  AbelianVarietyToOverCondition_3 → AbelianVarietyToOverCondition_9

def MatrixSiegelCondition_161 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, SiegelImpl Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)) * H z =
        G z * H (z + (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ))) →
    ∃ (P Q : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ) (e : ℕ), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧
      (∃ z, eval (fun c => expInProof_2 M Ω z c) Q ≠ 0) ∧
      ∀ z, G z * eval (fun c => expInProof_2 M Ω z c) Q = H z * eval (fun c => expInProof_2 M Ω z c) P

def AbelianVarietyToOverCondition_13 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
    N.det ≠ 0 →
    ∀ (f : A.functionField) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (G H h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧
        Differentiable ℂ G ∧ Differentiable ℂ H ∧ IsOpen V ∧ V.Nonempty ∧
        A.ToOverOpensCondition (A.levelMapImpl u N M) f h V ∧ (∀ z ∈ V, H z ≠ 0 ∧ h z = G z / H z) ∧
        ∀ v, u (N.mulVec v) = 0 → ∀ z, G (z + (M : ℂ) • v) * H z = G z * H (z + (M : ℂ) • v)

def AbelianVarietyToOverCondition_11 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
    N.det ≠ 0 →
    ∀ f : A.functionField, ∃ (W : A.toOver.left.Opens) (_ : Nonempty W) (s : Γ(A.toOver.left, W))
      (G H : (Fin A.dim → ℂ) → ℂ),
      (A.toOver.left.germToFunctionField W).hom s = f ∧ Differentiable ℂ G ∧ Differentiable ℂ H ∧
      (∃ z, H z ≠ 0) ∧
      ∀ z, ⊤ ≤ (Additive.toMul (A.levelMapImpl u N M z)).left ⁻¹ᵁ W →
        H z * AbelianVariety.sectionValue (Additive.toMul (A.levelMapImpl u N M z)).left W s = G z

def ArithmeticAbelianHeightsCondition_266 : Prop :=
  AbelianVarietyToOverCondition → AbelianVarietyToOverCondition_11 → AbelianVarietyToOverCondition_13

def ArithmeticAbelianHeightsCondition_363 : Prop :=
  MatrixSiegelCondition_22 → MatrixSiegelCondition_161 → AbelianVarietyToOverCondition_13 →
    IntermediateFieldAlgebraicClosure_8

end Arithmetic.AbelianHeights
