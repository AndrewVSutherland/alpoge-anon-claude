import Mathlib

noncomputable section
namespace ThetaFunctions
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def eeImpl (t : ℝ) : ℂ := exp (2 * Real.pi * I * t)
def subringIdentity (E : Matrix ι ι ℤ) (x y : ι → ℝ) : ℝ := x ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ y
def detIdentity (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := subringIdentity E (J *ᵥ x) x
def toSubmoduleInProof (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ)
def finrankIdentity (N : ℕ) (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ) / N

structure addSubmonoidInProof (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Prop where
  equivPerm_3 : Eᵀ = -E
  aevalIdentity : IsUnit E.det
  sq : J * J = -1
  sym : ∀ x y, subringIdentity E (J *ᵥ x) y = subringIdentity E (J *ᵥ y) x
  pos : ∀ x, x ≠ 0 → 0 < detIdentity E J x

def subringInProof_7 (E : Matrix ι ι ℤ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  fun p => eeImpl (subringIdentity E y p / 2) * f (p + y)
def integralBound (J : Matrix ι ι ℝ) (t : ℂ) (w : ι → ℝ) : ι → ℝ := t.re • w + t.im • J *ᵥ w

structure OpensDifferentiableAtToMulData (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (f : (ι → ℝ) → ℂ) : Prop where
  cont : Continuous f
  existsNeZeroInjective : ∀ q w, Differentiable ℂ fun t : ℂ =>
    subringInProof_7 E q f (integralBound J t w) * exp ((Real.pi * ‖t‖ ^ 2 * detIdentity E J w / 2 : ℝ) : ℂ)

structure intermediateFieldInProof (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop where
  mNePolynomial : addSubmonoidInProof E J
  differentiableAtGtTop : OpensDifferentiableAtToMulData E J θ
  mapsToIdentity : ∀ a : ι → ℤ, subringInProof_7 E (toSubmoduleInProof a) θ = θ ∨ subringInProof_7 E (toSubmoduleInProof a) θ = -θ
  even : ∀ x, θ (-x) = θ x
  ne : θ ≠ 0

def mulMemOfReal (c : ι → Fin 2) : ι → ℝ := fun i => ((c i : ℕ) : ℝ) / 2

def SubringCondition_5 (g : ℕ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) : Prop :=
  ∃ s : (ι → Fin 2) → ℂ, (∀ c, s c = 1 ∨ s c = -1) ∧ ∀ x y z w : ι → ℝ,
    (2 : ℂ) ^ g * (θ x * θ y * θ z * θ w) = ∑ c, s c *
      (subringInProof_7 E (mulMemOfReal c) θ ((1 / 2 : ℝ) • (x + y + z + w)) * subringInProof_7 E (mulMemOfReal c) θ ((1 / 2 : ℝ) • (x + y - z - w)) *
        subringInProof_7 E (mulMemOfReal c) θ ((1 / 2 : ℝ) • (x - y + z - w)) * subringInProof_7 E (mulMemOfReal c) θ ((1 / 2 : ℝ) • (x - y - z + w)))

structure SubmoduleMvPolynomialCondition (k : IntermediateField ℚ ℂ) (θ : (ι → ℝ) → ℂ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  int : ∀ N a, 0 < N → IsIntegral ℤ (θ (finrankIdentity N a))
  conj : ∀ (σ : ℂ ≃+* ℂ) N a, 0 < N → ‖σ (θ (finrankIdentity N a))‖ ≤ Real.exp η
  sup : ∀ x, ‖θ x‖ ≤ Real.exp η
  mem : ∀ a, θ (finrankIdentity 2 a) ∈ k
  ne : ∃ a, θ (finrankIdentity 2 a) ≠ 0

def FinrankIdentitySubringCondition (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) : Prop :=
  (∃ (κ : ℂ) (e : ι → ℤ), ∀ a, σ (θ (finrankIdentity N a)) = κ * subringInProof_7 E (finrankIdentity 2 e) θ (finrankIdentity N (u *ᵥ a))) ∧
  ∀ a b, σ (eeImpl (subringIdentity E (finrankIdentity N a) (finrankIdentity N b) / 2)) = eeImpl (subringIdentity E (finrankIdentity N (u *ᵥ a)) (finrankIdentity N (u *ᵥ b)) / 2)

def IsRat (W : Submodule ℝ (ι → ℝ)) : Prop := W ≤ Submodule.span ℝ {x | x ∈ W ∧ ∃ a, x = toSubmoduleInProof a}
def submoduleInProof_80 (J : Matrix ι ι ℝ) (ω : ι → ℝ) : Set (Submodule ℝ (ι → ℝ)) :=
  {W | IsRat W ∧ (∀ x ∈ W, J *ᵥ x ∈ W) ∧ ω ∈ W}
def Dual (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ)) (y : ι → ℝ) : Prop :=
  ∀ a ∈ L, ∃ z : ℤ, subringIdentity E y (toSubmoduleInProof a) = z

def isAlgebraicIff (z : Matrix ι ι ℤ) : Matrix ι ι ℚ := z.map (Int.cast : ℤ → ℚ)
def matrixInProof_4 (x : Matrix ι ι ℚ) : Matrix ι ι ℝ := x.map (Rat.cast : ℚ → ℝ)
def submoduleMatrix_63 (U : Set (Matrix ι ι ℚ)) : Submodule ℝ (Matrix ι ι ℝ) := Submodule.span ℝ (matrixInProof_4 '' U)
structure AddSubmonoidFormIsHomogeneousData (U : Set (Matrix ι ι ℚ)) (p : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  mem : ∀ x, p x ∈ U
  fix : ∀ x ∈ U, p x = x
  supportIdentity : ∀ x, ∀ y ∈ U, trace ((x - p x) * y) = 0
def MatrixSubmoduleCondition (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∃ p, AddSubmonoidFormIsHomogeneousData U p ∧ ∀ z : Matrix ι ι ℤ, ∃ z', (N : ℚ) • p (isAlgebraicIff z) = isAlgebraicIff z'
def MatrixDerivationCondition (U : Set (Matrix ι ι ℚ)) (X : ℝ) : Prop :=
  U ⊆ Submodule.span ℚ {x | x ∈ U ∧ ∃ z : Matrix ι ι ℤ, x = isAlgebraicIff z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
def MatrixMatrixCondition (E : Matrix ι ι ℤ) (x : Matrix ι ι ℚ) : Prop := xᵀ * isAlgebraicIff E + isAlgebraicIff E * x = 0
def MvPolynomialAlgOfSizeCondition (J : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, J * matrixInProof_4 x - matrixInProof_4 x * J ∈ submoduleMatrix_63 U
def LieSubalgebraMatrixCondition_2 (J : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) : Prop :=
  ∀ 𝔪 : LieSubalgebra ℚ (Matrix ι ι ℚ), J ∈ submoduleMatrix_63 (𝔪 : Set (Matrix ι ι ℚ)) → x ∈ 𝔪
def SubmoduleSpanCondition_19 (U : Set (Matrix ι ι ℚ)) : Prop :=
  U ⊆ Submodule.span ℚ {z | ∃ x ∈ U, ∃ y ∈ U, z = x * y - y * x}
structure IntegralIdentityLogCondition (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (𝔥 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  sp : ∀ x ∈ 𝔥, MatrixMatrixCondition E x
  mem : J ∈ submoduleMatrix_63 (𝔥 : Set (Matrix ι ι ℚ))
  aevalEqPolynomial : ∀ x ∈ 𝔥, ∀ y ∈ 𝔥, LieSubalgebraMatrixCondition_2 J (x * y - y * x)
def CoreCondition (N : ℤ) (x y : Matrix ι ι ℤ) : Prop := ∀ i j, N ∣ (x - y) i j
def MatrixMatrixCondition_7 (J : Matrix ι ι ℝ) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ ψ : Matrix ι ι ℤ, J * matrixInProof_4 (isAlgebraicIff ψ) = matrixInProof_4 (isAlgebraicIff ψ) * J → CoreCondition N (u * ψ) (ψ * u)
def MatrixCoreConditionCondition_3 (U : Set (Matrix ι ι ℚ)) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ x : Matrix ι ι ℤ, isAlgebraicIff x ∈ U → ∃ x' : Matrix ι ι ℤ, isAlgebraicIff x' ∈ U ∧ CoreCondition N (u * x) (x' * u)
structure MatrixLieSubalgebraColIdentityData (J : Matrix ι ι ℝ) (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  perfectFieldResidueField : SubmoduleSpanCondition_19 (𝔫 : Set (Matrix ι ι ℚ))
  sub : ∀ x ∈ 𝔫, LieSubalgebraMatrixCondition_2 J x
  colIdentity : ∀ x y, LieSubalgebraMatrixCondition_2 J x → LieSubalgebraMatrixCondition_2 J y → x * y - y * x ∈ 𝔫

end ThetaFunctions
