module
public import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.HeightConjectureDefs.MvPolynomialCoeff

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open CategoryTheory AlgebraicGeometry NumberField Module MvPolynomial

def expInProof_59 {g M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M)
    (z : Fin g → ℂ) : ℂ :=
  expInProof_2 M τ z c / expInProof_2 M τ z (arithmeticAbelianHeights_5 hM)

namespace AbelianVariety

variable {F : Type} [Field F]

def DetMulVecCondition_2 (A : AbelianVariety F) {σ : F →+* ℂ} {U : A.toOver.left.Opens}
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) : Prop :=
  AbelianVarietyToOverOpensToOverData t u ∧ N.det ≠ 0 ∧
    ∀ v, u (N.mulVec v) = 0 ↔ ∃ m : Fin A.dim ⊕ Fin A.dim → ℤ,
      v = (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def levelMapImpl (A : AbelianVariety F) {σ : F →+* ℂ} {n : ℕ} (u : (Fin n → ℂ) →+ A.points σ)
    (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) (z : Fin n → ℂ) : A.points σ :=
  u (N.mulVec ((M : ℂ)⁻¹ • z))

def ToOverOpensCondition (A : AbelianVariety F) {σ : F →+* ℂ} {n : ℕ} (ψ : (Fin n → ℂ) → A.points σ)
    (f : A.functionField) (h : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) : Prop :=
  ∃ (U : A.toOver.left.Opens) (_ : Nonempty U) (s : Γ(A.toOver.left, U)),
    (A.toOver.left.germToFunctionField U).hom s = f ∧
    ∀ z ∈ V, ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ U ∧
      h z = sectionValue (Additive.toMul (ψ z)).left U s

end AbelianVariety

def AbelianVarietyToOverCondition_5 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
    N.det ≠ 0 →
    (∀ (f : A.functionField) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
        DifferentiableOn ℂ h V ∧ A.ToOverOpensCondition (A.levelMapImpl u N M) f h V) ∧
    (∀ (f f' : A.functionField) (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V →
      V.Nonempty → A.ToOverOpensCondition (A.levelMapImpl u N M) f h V → A.ToOverOpensCondition (A.levelMapImpl u N M) f' h V →
      f = f') ∧
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.ToOverOpensCondition (A.levelMapImpl u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0

def IntermediateFieldAlgebraicClosure_9 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), SiegelImpl Ω → A.DetMulVecCondition_2 t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : CharZeroDerivationRankGermData A.dim M → L), i.comp (algebraMap K L) = σ →
      ArithmeticAbelianHeightsCondition i (expInProof M Ω) y → A.AlgebraicClosureCondition_2 (4 * M ^ 2) j →
    ∀ c : CharZeroDerivationRankGermData A.dim M, ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.functionField),
      ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      (∀ k, A.ToOverOpensCondition (A.levelMapImpl u N M) (f k) (h k) V) ∧
      ∀ z ∈ V, expInProof_59 hM Ω c z = ∑ k, i (a k) * h k z

def IntermediateFieldAlgebraicClosure_8 : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
      (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
      (u : (Fin A.dim → ℂ) →+ A.points σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), SiegelImpl Ω →
      A.DetMulVecCondition_2 t u N Ω →
    ∀ (f : A.functionField) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (P Q : MvPolynomial (CharZeroDerivationRankGermData A.dim M) ℂ) (e : ℕ) (h : (Fin A.dim → ℂ) → ℂ)
        (V : Set (Fin A.dim → ℂ)), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧ V ⊆ V₀ ∧
      IsOpen V ∧ V.Nonempty ∧ A.ToOverOpensCondition (A.levelMapImpl u N M) f h V ∧
      ∀ z ∈ V, eval (fun c => expInProof_2 M Ω z c) Q ≠ 0 ∧
        h z = eval (fun c => expInProof_2 M Ω z c) P / eval (fun c => expInProof_2 M Ω z c) Q

def AbelianVarietyCondition_4 : Prop :=
  MatrixSiegelCondition_22 → MatrixSiegelCondition_62 → MatrixSiegelCondition_34 → AbelianVarietyToOverCondition_5 →
    IntermediateFieldAlgebraicClosure_9 → IntermediateFieldAlgebraicClosure_8 → AbelianVarietyFunctionFieldCondition →
    IntermediateFieldAlgebraicClosure_4

def IntermediateFieldAlgebraicClosure_5 : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), SiegelImpl Ω → A.DetMulVecCondition_2 t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : CharZeroDerivationRankGermData A.dim M → L), i.comp (algebraMap K L) = σ →
      ArithmeticAbelianHeightsCondition i (expInProof M Ω) y → A.AlgebraicClosureCondition_2 (4 * M ^ 2) j →
      IdealMvPolynomialCondition_10 L i Ω M

def AbelianVarietyCondition_5 : Prop :=
  MatrixSiegelCondition_22 → MatrixSiegelCondition_29 → AbelianVarietyToOverCondition_5 → IntermediateFieldAlgebraicClosure_9 →
    AbelianVarietyFunctionFieldCondition → IntermediateFieldAlgebraicClosure_5

end Arithmetic.AbelianHeights
