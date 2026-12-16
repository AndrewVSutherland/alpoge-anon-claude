import P.PureShimuraVarieties.LieLattices.BallX

set_option autoImplicit false
noncomputable section
namespace PureShimura.N
open Matrix Complex Filter Topology PureShimura.Dt NormedSpace

def ExpSubmoduleCondition : Prop := (∀ (n : ℕ) (A : FlipCondition n ℝ), (∀ (c : ℝ) v, A *ᵥ v = c • v → exp A *ᵥ v = Real.exp c • v) ∧
    (∀ S : Submodule ℝ (MatrixMvPolynomialCondition n ℝ), (∀ v ∈ S, A *ᵥ v ∈ S) → ∀ v ∈ S, exp A *ᵥ v ∈ S) ∧ exp A * exp (-A) = 1) ∧
  ∀ D : Dt, Continuous (fun Z => exp (ad D.L ℝ Z)) ∧
    ∀ Z, ad D.L ℝ Z ^ 3 = 0 → (exp (ad D.L ℝ Z)).map ofReal = D.e2 (comapIdentity Z)
def LT : Prop := ∀ (D : Dt) (S : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)), (∀ y ∈ D.X, ∀ v, ∃ s ∈ S, colIdentity D ℝ y (v - s) = 0) →
  (∀ y ∈ D.X, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[D.X] y, ∃ Z ∈ S, ‖Z‖ < ε ∧ x = exp (ad D.L ℝ Z) *ᵥ y) ∧
  ∀ p : MatrixMvPolynomialCondition D.n ℝ → Prop, (∀ x ∈ D.X, ∀ Z ∈ S, p x → p (exp (ad D.L ℝ Z) *ᵥ x)) → ∀ x ∈ D.X, ∀ y ∈ D.X, p x → p y
def IsCompactMonotoneCondition : Prop := EqvSymCondition → SubfieldCountableCondition → NumberFieldSubmoduleCondition → ExpSubmoduleCondition → LT
def ElimValuationSubringCondition : Prop := ∀ (D : Dt), ∀ K ⊆ D.X, IsCompact K → ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ D.summableGtExp x *ᵥ v
def BasisAevalIdentityCondition : Prop := ∀ (n r : ℕ) (V : ℕ → CoeffConstantZeroCondition n) (S : ℕ → MatrixMvPolynomialCondition n ℝ) (O : ℕ → Set (MatrixMvPolynomialCondition n ℝ)), Monotone V → V 0 = ⊥ →
  (∀ i < r, S i ∈ submoduleInProof_2 (V (i + 1)) ∧ S i ∉ submoduleInProof_2 (V i) ∧ O i ∈ 𝓝 (S i)) →
  ∃ (m : ℕ) (N : Fin m → MatrixMvPolynomialCondition n ℤ) (k : Fin m → ℕ) (c : Fin m → MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] ℝ), LinearIndependent ℤ N ∧
    (∀ j, k j < r ∧ zeroLocusGt (N j) ∈ V (k j + 1) ∧ (∃ s : ℝ, 0 < s ∧ s • isAdicCompleteIdeal (zeroLocusGt (N j)) ∈ O (k j)) ∧ 0 < c j (S (k j)) ∧
      ∀ v ∈ submoduleInProof_2 (V (k j)), c j v = 0) ∧ ∀ v ∈ submoduleInProof_2 (V r), v = ∑ j, c j v • isAdicCompleteIdeal (zeroLocusGt (N j))

end PureShimura.N
