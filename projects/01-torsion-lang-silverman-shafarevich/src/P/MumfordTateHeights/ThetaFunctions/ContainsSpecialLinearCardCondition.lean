import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.MumfordTateHeights.SymplecticBlockEmbeddings.Hscalar
set_option autoImplicit false
noncomputable section
namespace ThetaFunctions
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ContainsSpecialLinearCardCondition_34 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → MatrixDerivationCondition (U : Set (Matrix ι ι ℚ)) X → MatrixDerivationCondition (matrixInProof_78 (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (TraceMatrixCondition (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, MvPolynomialIsHomogeneousCondition_2 (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)
def ContainsSpecialLinearCardCondition_21 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 2 R₀ ∧
  ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → MatrixDerivationCondition U X → MatrixDerivationCondition U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → MatrixDerivationCondition {x | MatrixMatrixCondition E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), MatrixDerivationCondition (U : Set (Matrix ι ι ℚ)) X → MatrixDerivationCondition (U' : Set (Matrix ι ι ℚ)) X →
    MatrixDerivationCondition ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    MatrixDerivationCondition ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ MatrixDerivationCondition (matrixInProof_96 (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)
def ContainsSpecialLinearCardCondition_28 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), addSubmonoidInProof E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, matrixInProof_4 P *ᵥ x ∈ W) ∧ (∀ x ∈ W, matrixInProof_4 P *ᵥ x = x) ∧
    (∀ x y, subringIdentity E (matrixInProof_4 P *ᵥ x) y = subringIdentity E x (matrixInProof_4 P *ᵥ y)) ∧ P ∈ subalgebraEnd_2 J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c
def ContainsSpecialLinearCardCondition_25 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 4 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), intermediateFieldInProof E J θ → SubmoduleMvPolynomialCondition k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  padicAlgCl J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → DualCondition E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * isAlgebraicIff E * isAlgebraicIff a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * isAlgebraicIff E * isAlgebraicIff a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * isAlgebraicIff E * w').trace = z
def ContainsSpecialLinearCardCondition_46 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 3 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), addSubmonoidInProof E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → padicAlgCl J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * isAlgebraicIff E * y).trace = (xᵀ * isAlgebraicIff E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (isAlgebraicIff z) = isAlgebraicIff z') ∧
    ∀ (N : ℤ) u, MatrixMatrixCondition_7 J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (isAlgebraicIff u) = isAlgebraicIff (u + N • m)
def ContainsSpecialLinearCardCondition_23 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 5 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), intermediateFieldInProof E J θ → SubmoduleMvPolynomialCondition k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  SubmoduleSpanCondition_19 (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, LieSubalgebraMatrixCondition_2 J x) → MvPolynomialIsHomogeneousCondition_2 (𝔫 : Set (Matrix ι ι ℚ)) q →
  DualCondition E θ k (fun N u => MatrixMatrixCondition_7 J N u ∧ MatrixCoreConditionCondition_3 (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  MatrixDerivationCondition (subalgebraEnd_2 J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, MvPolynomialIsHomogeneousCondition_2 (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

end ThetaFunctions
