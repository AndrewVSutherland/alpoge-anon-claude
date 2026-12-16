import P.SpecialClosureComplexity.AdicCongruenceSubgroups.FactorizationGeneralLinearGroup

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity
open Matrix
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition)
def PrimrecConstCondition (D : Dt) (U : CoeffConstantZeroCondition D.n) : Prop := ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U
def SubmoduleSpanCondition_20 : Prop := ∀ n : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ m ≤ n, ∀ (v : Fin m → Fin m → ℤ) (S : Set (Fin m)) i, (∀ j k, |v j k| ≤ n) →
  v i ∉ Submodule.span ℤ (v '' S) → ∃ ν, ¬ (q : ℤ) ∣ ν ⬝ᵥ v i ∧ ∀ j ∈ S, (q : ℤ) ∣ ν ⬝ᵥ v j
def ValuationSubringCondition_2 : Prop := ∀ n (L : LieLattice n) T (R : AdicIndexBounds.MemLineSpanInclData L T) (V : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)), (pts L).Nonempty → Lie.Sub L V →
  (∀ j, R.z j ∈ V → R.z (R.valuationSubringInProof_2 j) ∈ V) → ∀ i, (R.A · i) ∈ Submodule.span ℤ ((fun j => (R.A · j)) '' {j | R.z j ∈ V}) → R.z i ∈ V
def SubmoduleCondition_27 : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y U (B : ℕ), D.IntegralIdentityLogCondition U y → D.MatrixSubmoduleCondition U B → PrimrecConstCondition D U →
  ∃ x 𝔱 δ, DimFinrankCondition D y U 0 ((B + 2) ^ c) x 𝔱 δ ∧ 𝔱 ≤ U
def SubmoduleCondition_36 : Prop := ∀ D, IsStarProjectionCondition D → ∃ n c : ℕ, ∀ y U (B : ℕ), D.IntegralIdentityLogCondition U y → D.MatrixSubmoduleCondition U B → PrimrecConstCondition D U →
  ∃ (D₁ : Dt) (ι : submoduleInProof_31 D D₁) (X N s : ℕ) (τ : Fin s → FlipCondition D₁.n ℚ), IsStarProjectionCondition D₁ ∧ D₁.n ≤ n ∧ PrimeMatrixCondition D D₁ ι X X ∧ X + N ≤ (B + 2) ^ c ∧ 0 < N ∧
    (∀ j, D₁.Hom D₁ (τ j) ∧ MvPolynomialIsHomogeneousCondition_2 N (τ j)) ∧ (∀ a, a ∈ U ↔ ∀ j, τ j *ᵥ ι *ᵥ a = ι *ᵥ a) ∧
    ∀ M, 0 < M → 3 ∣ M → ∀ γ ∈ D.subMembership M, ∃ β ∈ D₁.subMembership M, ι * isAlgebraicIff γ.1 = isAlgebraicIff β.1 * ι
def SubmoduleConditionSubmoduleCondition_3 : Prop := SubmoduleSpanCondition_20 → ValuationSubringCondition_2 → SubmoduleCondition_27 → AdicIndexBounds.PolynomialIsIntegralCondition → AdicIndexBounds.IntermediateFieldIsAlgClosed → AdicIndexBounds.NumberFieldSubringCondition_2 → AdicIndexBounds.PtsMatrixCondition → AdicIndexBounds.SubsemiringDepAevalIffCondition → SubmoduleCondition_36
def SubmoduleSubMembershipCondition : Prop := ∀ D D₁ (ι : submoduleInProof_31 D D₁) N X, IsStarProjectionCondition D → IsStarProjectionCondition D₁ → PrimeMatrixCondition D D₁ ι N X → ∃ (e : ℕ) (j : MatrixMvPolynomialCondition D.n ℝ → ℂ), 0 < e ∧ e ≤ D₁.n ∧
  (∀ y ∈ D.X, j y ≠ 0) ∧ ∀ Γ ≤ D.subMembership 3, ∀ Γ₁ ≤ D₁.subMembership 3, (∀ γ ∈ Γ, ∃ β ∈ Γ₁, ι * isAlgebraicIff γ.1 = isAlgebraicIff β.1 * ι) → ∀ k, ∀ f ∈ finiteDimensionalAdjoin D₁ Γ₁ k,
    (fun y => j y ^ k * f (aevalIff_2 ι y)) ∈ finiteDimensionalAdjoin D Γ (e * k)
def SubmoduleConditionCondition_43 (S : EvenAevalIdentityValuationData) : Prop := InvariantKernel.EtaleCoordinatesCondition S → SubmoduleCondition_36 → SubmoduleSubMembershipCondition → CutOutInWeightRowCondition → subalgebraInProof_28
end PureShimura.SpecialClosureComplexity
