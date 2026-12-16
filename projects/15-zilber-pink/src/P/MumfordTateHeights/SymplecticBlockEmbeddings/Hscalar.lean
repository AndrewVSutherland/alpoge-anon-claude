import P.MumfordTateHeights.ThetaFunctions.DualAddSubgroup

noncomputable section
namespace ThetaFunctions
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def MvPolynomialIsHomogeneousCondition_2 (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : Matrix ι ι ℤ, ∃ B : Matrix ι ι ℤ, isAlgebraicIff B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • isAlgebraicIff A - isAlgebraicIff B) * Y).trace = 0
def TraceMatrixCondition (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, (∀ y ∈ U, (x * y).trace = 0) → x = 0
def matrixInProof_78 (U : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, (x * y).trace = 0}
def matrixInProof_96 (U U' : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, x * y - y * x ∈ U'}
def subalgebraEnd_2 (J : Matrix ι ι ℝ) : Set (Matrix ι ι ℚ) := {x | J * matrixInProof_4 x = matrixInProof_4 x * J}
def Std (E : Matrix ι ι ℤ) : Prop := E * E = -1 ∧ ∀ i j, |E i j| ≤ 1
def valuationLePow {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R := blockDiagonal fun _ => A
def comapIffValuation_3 {R : Type} (x : Matrix ι ι R) : ι × ι → R := fun p => x p.1 p.2
def finrankEqSubmodule (θ : (ι → ℝ) → ℂ) (x : ι × ι → ℝ) : ℂ := ∏ j, θ fun i => x (i, j)
structure padicAlgCl (J : Matrix ι ι ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  mt : ∀ x, LieSubalgebraMatrixCondition_2 J x → x ∈ C
  cenImpl : subalgebraEnd_2 J = matrixInProof_96 C {0}
  nd : TraceMatrixCondition (C : Set (Matrix ι ι ℚ))
  least : ∃ W, IsLeast (submoduleInProof_80 (valuationLePow J) (toSubmoduleInProof (comapIffValuation_3 (2 • (1 : Matrix ι ι ℤ))))) W ∧
    ∀ x, comapIffValuation_3 x ∈ W ↔ x ∈ submoduleMatrix_63 (C : Set (Matrix ι ι ℚ))

def D0Impl : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (s : ℂ), s ≠ 0 → (intermediateFieldInProof E J θ → intermediateFieldInProof E J (s • θ)) ∧ (∀ g, SubringCondition_5 g E θ → SubringCondition_5 g E (s • θ)) ∧
  ∀ k Q, DualCondition E θ k Q → DualCondition E (s • θ) k Q

def MatrixIntermediateFieldCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (g : ℕ) (k : IntermediateField ℚ ℂ) (η : ℝ), intermediateFieldInProof E J θ → SubringCondition_5 g E θ → I ∈ k → 0 ≤ η →
  (∀ c, θ (mulMemOfReal c) ∈ k ∧ IsIntegral ℤ (θ (mulMemOfReal c)) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (θ (mulMemOfReal c))‖ ≤ Real.exp η) →
  SubmoduleMvPolynomialCondition k ((2 : ℂ) ^ g • θ) (η + g + Fintype.card ι)

def MatrixSubringIdentityCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ),
  (∀ x y : Matrix ι ι ℝ, subringIdentity (valuationLePow E) (comapIffValuation_3 x) (comapIffValuation_3 y) = (xᵀ * matrixInProof_4 (isAlgebraicIff E) * y).trace ∧ valuationLePow x *ᵥ comapIffValuation_3 y = comapIffValuation_3 (x * y)) ∧
  (addSubmonoidInProof E J → addSubmonoidInProof (valuationLePow E) (valuationLePow J)) ∧ (Std E → Std (valuationLePow E)) ∧ (intermediateFieldInProof E J θ → intermediateFieldInProof (valuationLePow E) (valuationLePow J) (finrankEqSubmodule θ)) ∧
  (∀ k η, SubmoduleMvPolynomialCondition k θ η → SubmoduleMvPolynomialCondition k (finrankEqSubmodule θ) (Fintype.card ι * η)) ∧
  ∀ N (σ : ℂ ≃+* ℂ) u, FinrankIdentitySubringCondition E θ N σ u → FinrankIdentitySubringCondition (valuationLePow E) (finrankEqSubmodule θ) N σ (valuationLePow u)

def R1Impl : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Submodule ℚ (Matrix ι ι ℚ)),
  matrixInProof_78 (matrixInProof_78 (U : Set (Matrix ι ι ℚ))) = U ∧ (∀ x, matrixInProof_4 x ∈ submoduleMatrix_63 (U : Set (Matrix ι ι ℚ)) ↔ x ∈ U) ∧
  ∀ Y, Y ∈ submoduleMatrix_63 (U : Set (Matrix ι ι ℚ)) ↔ ∀ B ∈ matrixInProof_78 (U : Set (Matrix ι ι ℚ)), (matrixInProof_4 B * Y).trace = 0

def SubmoduleMatrixCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → MatrixDerivationCondition (U : Set (Matrix ι ι ℚ)) X → MatrixDerivationCondition (matrixInProof_78 (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (TraceMatrixCondition (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, MvPolynomialIsHomogeneousCondition_2 (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)

def DerivationMvPowerSeriesCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → MatrixDerivationCondition U X → MatrixDerivationCondition U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → MatrixDerivationCondition {x | MatrixMatrixCondition E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), MatrixDerivationCondition (U : Set (Matrix ι ι ℚ)) X → MatrixDerivationCondition (U' : Set (Matrix ι ι ℚ)) X →
    MatrixDerivationCondition ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    MatrixDerivationCondition ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ MatrixDerivationCondition (matrixInProof_96 (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)

def submoduleMatrix_5 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
  (∀ T : Finset (Matrix ι ι ℤ), ∃ e : ℕ, 0 < e ∧ ∀ (N : ℤ) (A : Matrix ι ι ℤ), (∀ B ∈ T, e * N ∣ (B * A).trace) →
    ∃ A₀, (∀ B ∈ T, (B * A₀).trace = 0) ∧ CoreCondition N A A₀) ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (A : Matrix ι ι ℤ),
    (∀ N : ℕ, 0 < N → ∃ B, isAlgebraicIff B ∈ U ∧ CoreCondition N A B) → isAlgebraicIff A ∈ U

def LieSubalgebraMatrixCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ))
  (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), SubmoduleSpanCondition_19 (𝔫 : Set (Matrix ι ι ℚ)) → 0 < q → 0 < δ →
  (∀ u ∈ 𝒰, IsCoprime u.det q ∧ MatrixCoreConditionCondition_3 (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, isAlgebraicIff x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, isAlgebraicIff x ∈ 𝔫 → (∀ y, isAlgebraicIff y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j

def E1Impl : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), addSubmonoidInProof E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, matrixInProof_4 P *ᵥ x ∈ W) ∧ (∀ x ∈ W, matrixInProof_4 P *ᵥ x = x) ∧
    (∀ x y, subringIdentity E (matrixInProof_4 P *ᵥ x) y = subringIdentity E x (matrixInProof_4 P *ᵥ y)) ∧ P ∈ subalgebraEnd_2 J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c

def AlgebraicNumbersCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ), addSubmonoidInProof E J → ∃ C, padicAlgCl J C

def E3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), intermediateFieldInProof E J θ → SubmoduleMvPolynomialCondition k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  padicAlgCl J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → DualCondition E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * isAlgebraicIff E * isAlgebraicIff a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * isAlgebraicIff E * isAlgebraicIff a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * isAlgebraicIff E * w').trace = z

def SubPairwiseCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), addSubmonoidInProof E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → padicAlgCl J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * isAlgebraicIff E * y).trace = (xᵀ * isAlgebraicIff E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (isAlgebraicIff z) = isAlgebraicIff z') ∧
    ∀ (N : ℤ) u, MatrixMatrixCondition_7 J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (isAlgebraicIff u) = isAlgebraicIff (u + N • m)

def FullCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), intermediateFieldInProof E J θ → SubmoduleMvPolynomialCondition k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  SubmoduleSpanCondition_19 (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, LieSubalgebraMatrixCondition_2 J x) → MvPolynomialIsHomogeneousCondition_2 (𝔫 : Set (Matrix ι ι ℚ)) q →
  DualCondition E θ k (fun N u => MatrixMatrixCondition_7 J N u ∧ MatrixCoreConditionCondition_3 (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  MatrixDerivationCondition (subalgebraEnd_2 J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, MvPolynomialIsHomogeneousCondition_2 (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

def subfieldInProof_4 : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 4 • y) → ∀ x, ρ x = x

def hcoordEach : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (κ : Type) [Fintype κ] (x : κ → ℂ)
  (S : Finset (κ → ℂ)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → (fun i => σ (x i)) ∈ S) →
  ∃ k' : IntermediateField ℚ ℂ, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * S.card ∧ ∀ i, x i ∈ k'

def NumberFieldLamCondition : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (x : ℂ) (η : ℝ), x ∈ k → x ≠ 0 → 0 ≤ η →
  IsIntegral ℤ x → (∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ Real.exp η) → Real.exp (-(Module.finrank ℚ k * η)) ≤ ‖x‖

def hscalarImpl : Prop := ∀ (L : Type) [Field L] [NumberField L] (κ : Type) [Fintype κ] (y : κ → L), y ≠ 0 →
  ∃ s : L, s ≠ 0 ∧ ∀ i, IsIntegral ℤ (s * y i) ∧ ∀ φ : L →+* ℂ, ‖φ (s * y i)‖ ≤ Real.exp (Height.logHeight y)

end ThetaFunctions
