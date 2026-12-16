import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.TorsionPoints
import P.SiegelModularVarieties.LieNormalizers.LieNormalizer
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure ErgodicMeasurableCondition {Γ : Type} [Group Γ] (π : Γ →* submoduleAddSubmonoid g) (b : Γ → subringInProof_9 g r ℚ) (c : Γ → subalgebraInProof_3 r ℚ) : Prop where
  subIsSymm : ∀ γ, (c γ).IsSymm
  boundedDegree_11 : ∀ γ δ, b (γ * δ) = b γ + castMatrix ℚ (π γ) * b δ
  coeffMemW : ∀ γ δ, c (γ * δ) = c γ + c δ + (2 : ℚ)⁻¹ • bkImpl (b γ) (castMatrix ℚ (π γ) * b δ)
def traceMvPolynomial (H : matrixSymplecticGroup g ℝ) (x y : subringInProof_9 g r ℝ) : ℝ := (xᵀ * H * y).trace
structure MvPolynomialSubgroupSubmoduleStab (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e)) (Γ : Subgroup (submoduleAddSubmonoid G)) (g r : ℕ) extends PderivGtCondition S Γ g where
  v : submoduleInProof_9 G → subringInProof_9 g r ℝ
  s₁ : submoduleInProof_9 G → subalgebraInProof_3 r ℝ
  s₂ : submoduleInProof_9 G → subalgebraInProof_3 r ℝ
  b : Γ → subringInProof_9 g r ℚ
  c : Γ → subalgebraInProof_3 r ℚ
  castGtDistinct : ErgodicMeasurableCondition π b c
  ran : ∀ p ∈ S, AnalyticOnNhdMatrixCondition ℝ v {p.2.1} ∧ AnalyticOnNhdMatrixCondition ℝ s₁ {p.2.1} ∧ AnalyticOnNhdMatrixCondition ℝ s₂ {p.2.1} ∧ (s₁ p.2.1).IsSymm ∧ (s₂ p.2.1).IsSymm
  law : ∀ γ : Γ, ∀ p ∈ S, v (submoduleInProof_13 γ.1 p.2.1) = castMatrix ℝ (π γ) * v p.2.1 + matrixInProof_4 (b γ) ∧ s₂ (submoduleInProof_13 γ.1 p.2.1) = s₂ p.2.1 ∧
    s₁ (submoduleInProof_13 γ.1 p.2.1) = s₁ p.2.1 + matrixInProof_4 (c γ) + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 (b γ)) (castMatrix ℝ (π γ) * v p.2.1)
  cr : ∀ p ∈ S, ∀ z, matrixInProof_35 ℝ v p.2.1 (I • z) = -(castAddNatAdd (pr p.2.1) * matrixInProof_35 ℝ v p.2.1 z) ∧
    matrixInProof_35 ℝ s₂ p.2.1 (I • z) = matrixInProof_35 ℝ s₁ p.2.1 z - (2 : ℝ)⁻¹ • bkImpl (v p.2.1) (matrixInProof_35 ℝ v p.2.1 z)
  matrixEqFinitePlace : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ HsInProof, traceMvPolynomial (matrixCardIdentity (pr (β u).2.1)) (v (β u).2.1) (v (β u).2.1) ≤ C * zilberPinkHeightsIdentity u ∧
    ∀ i j, |s₂ (β u).2.1 i j| ≤ C * (1 + u.im)
def Stab {Γ : Type} [Group Γ] (π : Γ →* submoduleAddSubmonoid g) (B : Submodule ℚ (subringInProof_9 g r ℚ)) : Prop := ∀ γ, ∀ x ∈ B, castMatrix ℚ (π γ) * x ∈ B
def SubringSubalgebraCondition_13 {Γ : Type} [Group Γ] (π : Γ →* submoduleAddSubmonoid g) (b : Γ → subringInProof_9 g r ℚ) (B : Submodule ℚ (subringInProof_9 g r ℚ)) : Prop :=
  ∀ μ : subringInProof_9 g r ℚ →ₗ[ℚ] ℚ, (fun γ => μ (b γ)) ∈ aevalEqZero_4 π → ∀ x ∈ B, μ x = 0
def SubalgebraSubringCondition_6 {Γ : Type} (b : Γ → subringInProof_9 g r ℚ) (c : Γ → subalgebraInProof_3 r ℚ) (B : Submodule ℚ (subringInProof_9 g r ℚ)) (L : Sub r) : Prop :=
  ∀ (l : subalgebraInProof_3 r ℚ →ₗ[ℚ] ℚ) (μ : subringInProof_9 g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ y ∈ B, l (bkImpl x y) = 0) →
    (∀ γ, l (c γ) + μ (b γ) = 0) → ∀ A ∈ L, l A = 0
structure SubringSubalgebraSubmoduleStabData {Γ : Type} [Group Γ] (π : Γ →* submoduleAddSubmonoid g) (b : Γ → subringInProof_9 g r ℚ) (c : Γ → subalgebraInProof_3 r ℚ)
    (B : Submodule ℚ (subringInProof_9 g r ℚ)) (L : Sub r) : Prop where
  castGtDistinct : ErgodicMeasurableCondition π b c
  mean : CastMatrixCondition π
  adjoinLeSubmodule : Stab π B
  mem : ∀ γ, b γ ∈ B ∧ c γ ∈ L
  subalgebraEvalGt : SubringSubalgebraCondition_13 π b B
  finsuppEqAdd_3 : SubalgebraSubringCondition_6 b c B L
variable {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule G d e)} {Γ : Subgroup (submoduleAddSubmonoid G)}
structure SubmoduleSubringStabData (X : MvPolynomialSubgroupSubmoduleStab h S Γ g r) (B : Submodule ℚ (subringInProof_9 g r ℚ)) (y : subringInProof_9 g r ℝ) : Prop where
  adjoinLeSubmodule : Stab X.π B
  mem : ∀ γ, X.b γ ∈ B
  subalgebraEvalGt : SubringSubalgebraCondition_13 X.π X.b B
  inv : ∀ γ, castMatrix ℝ (X.π γ) * y = y
  pt : ∀ p ∈ S, X.v p.2.1 - y ∈ submoduleMatrix_6 ℝ B ∧ ∀ x ∈ submoduleMatrix_6 ℝ B, castAddNatAdd (X.pr p.2.1) * x ∈ submoduleMatrix_6 ℝ B
def subringInProof_7 (X Y : MvPolynomialSubgroupSubmoduleStab h S Γ g r) (v₀ : subringInProof_9 g r ℚ) : Prop := Y.toPderivGtCondition = X.toPderivGtCondition ∧ (∀ x, Y.v x = X.v x - matrixInProof_4 v₀ ∧
    Y.s₁ x = X.s₁ x - (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 v₀) (X.v x) ∧ Y.s₂ x = X.s₂ x) ∧
  ∀ γ, Y.b γ = X.b γ + castMatrix ℚ (X.π γ) * v₀ - v₀ ∧ Y.c γ = X.c γ + (2 : ℚ)⁻¹ • bkImpl (X.b γ) (castMatrix ℚ (X.π γ) * v₀) -
    (2 : ℚ)⁻¹ • bkImpl v₀ (X.b γ + castMatrix ℚ (X.π γ) * v₀)
structure SubalgebraEndIdemSupportIdentityData (X : MvPolynomialSubgroupSubmoduleStab h S Γ g r) (𝔫 : Lie g) (B : Submodule ℚ (subringInProof_9 g r ℚ)) (L : Sub r) : Prop where
  mon : MonomialTotalDegreeCondition ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
  triImpl : ConstVarSaturationData 𝔫 B L
  canonicalHeights_4 : SubringSubalgebraSubmoduleStabData X.π X.b X.c B L
  aevalDistinct : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ submoduleMatrix_6 ℝ B ∧ X.s₁ p.2.1 - X.s₁ q.2.1 ∈ submoduleMatrix_6 ℝ L ∧
    X.s₂ p.2.1 - X.s₂ q.2.1 ∈ submoduleMatrix_6 ℝ L
  inlEqMvPolynomial : ∀ p ∈ S, (∀ x ∈ B, castAddNatAdd (X.pr p.2.1) * matrixInProof_4 x ∈ submoduleMatrix_6 ℝ B ∧ bkImpl (X.v p.2.1) (matrixInProof_4 x) ∈ submoduleMatrix_6 ℝ L) ∧
    ∀ a ∈ 𝔫, toR a * X.v p.2.1 ∈ submoduleMatrix_6 ℝ B
end
def IsTranscendenceBasisSubringCondition (P : ∀ {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule G d e)}
    {Γ : Subgroup (submoduleAddSubmonoid G)}, MvPolynomialSubgroupSubmoduleStab h S Γ g r → Prop) : Prop :=
  ∀ (G g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
    (Γ : Subgroup (submoduleAddSubmonoid G)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S → ∀ X : MvPolynomialSubgroupSubmoduleStab h S Γ g r, P X

def SubmoduleMatrixCondition_4 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n],
  (∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), x ∈ submoduleMatrix_6 ℝ K ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) ∧
  ∀ N : Submodule ℝ (Matrix m n ℝ), (∀ μ : Matrix m n ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    ∀ x ∈ N, ((matrixInProof_4 (μ.map l))ᵀ * x).trace = 0) → ∃ K : Submodule ℚ (Matrix m n ℚ), submoduleMatrix_6 ℝ K = N
def SubringStabCondition : Prop := IsTranscendenceBasisSubringCondition fun X => ∀ v₀, ∃ Y, subringInProof_7 X Y v₀
def StabSubringCondition_5 : Prop := LamAlgebraicNumbersCondition → AnalyticOnNhdMapsToCondition_2 → SubringStabCondition
def StabSubringCondition_3 : Prop := IsTranscendenceBasisSubringCondition fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → ∃ P : subringInProof_9 g r ℝ →ₗ[ℝ] subringInProof_9 g r ℝ,
  (∀ x, P x ∈ submoduleMatrix_6 ℝ K) ∧ (∀ x ∈ submoduleMatrix_6 ℝ K, P x = x) ∧ (∀ γ x, P (castMatrix ℝ (X.π γ) * x) = castMatrix ℝ (X.π γ) * P x) ∧
    ∀ p ∈ S, ∀ x y, traceMvPolynomial (matrixCardIdentity (X.pr p.2.1)) (P x) y = traceMvPolynomial (matrixCardIdentity (X.pr p.2.1)) x (P y)
def StabSubringCondition_6 : Prop := ArithmeticUnivCondition → AffineHeightInlIdentityCondition → SSImpl → StabSubringCondition_3
def StabSubringCondition_4 : Prop := IsTranscendenceBasisSubringCondition fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → (∀ γ, X.b γ ∈ K) →
  ∃ y : subringInProof_9 g r ℝ, (∀ γ, castMatrix ℝ (X.π γ) * y = y) ∧ ∀ p ∈ S, X.v p.2.1 - y ∈ submoduleMatrix_6 ℝ K
def IdealConditionSubringCondition : Prop := U1Impl → LamAlgebraicNumbersCondition → IdealCondition → SubmoduleIdealConditionCondition → MvPolynomialSubgroupCondition_9 → MatrixPosDefCondition_4 → MvPolynomialSubgroupCondition_6 → StabSubringCondition_3 → StabSubringCondition_4
def SubringSubmoduleCondition_5 : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* submoduleAddSubmonoid g) (b : Γ → subringInProof_9 g r ℚ) (K : Submodule ℚ (subringInProof_9 g r ℚ)),
  CastMatrixCondition π → (∀ γ δ, b (γ * δ) = b γ + castMatrix ℚ (π γ) * b δ) →
    (∀ μ : subringInProof_9 g r ℚ →ₗ[ℚ] ℚ, (∀ x ∈ K, μ x = 0) → (fun γ => μ (b γ)) ∈ aevalEqZero_4 π) →
    ∃ v₀ : subringInProof_9 g r ℚ, ∀ γ, b γ + castMatrix ℚ (π γ) * v₀ - v₀ ∈ K
def D0Impl : Prop := IsTranscendenceBasisSubringCondition fun {_ g r _ _ _ _ _ S _} X =>
  (∀ μ : subringInProof_9 g r ℚ, (fun γ => (μᵀ * X.b γ).trace) ∈ aevalEqZero_4 X.π →
    ∀ p ∈ S, ∀ q ∈ S, ((matrixInProof_4 μ)ᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) ∧
  ∀ μ : subringInProof_9 g r ℝ, (∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    (fun γ => ((μ.map l)ᵀ * X.b γ).trace) ∈ aevalEqZero_4 X.π
def TorsionPointsSubmoduleCondition : Prop := TorsionPointsImpl → MvPolynomialSubgroupCondition_30 → SubringSubmoduleCondition_5 → SubringStabCondition → StabSubringCondition_4 → D0Impl
def SubmoduleSpanCondition_21 : Prop := IsTranscendenceBasisSubringCondition fun {_ _ _ _ _ _ _ _ S _} X =>
  ∀ x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1},
    (∀ γ, castMatrix ℝ (X.π γ) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}) ∧
    ∀ p ∈ S, castAddNatAdd (X.pr p.2.1) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}
def SubringStabCondition_2 : Prop := MvPolynomialSubgroupCondition_6 → SubmoduleCondition_13 → SubmoduleSpanCondition_21
def uniformPointsIffValuationSubring : Prop := IsTranscendenceBasisSubringCondition fun X => ∃ v₀ Y B y, subringInProof_7 X Y v₀ ∧ SubmoduleSubringStabData Y B y
def StabSubringCondition : Prop := MvPolynomialSubgroupCondition_30 → SubmoduleMatrixCondition_4 → SubringSubmoduleCondition_5 → SubringStabCondition → StabSubringCondition_4 → D0Impl → SubmoduleSpanCondition_21 → uniformPointsIffValuationSubring
def StabSubringCondition_2 : Prop := IsTranscendenceBasisSubringCondition fun {_ g r _ _ _ _ _ S _} X => ∀ B, Stab X.π B → ∀ χ : subringInProof_9 g r ℝ →ₗ[ℝ] ℝ,
  (∀ γ, ∀ x ∈ submoduleMatrix_6 ℝ B, χ (castMatrix ℝ (X.π γ) * x) = χ x) →
    ∃ C : ℝ, ∀ p ∈ S, ∀ x ∈ submoduleMatrix_6 ℝ B, χ x ^ 2 ≤ C * traceMvPolynomial (matrixCardIdentity (X.pr p.2.1)) x x
def SubalgebraSubringCondition_4 : Prop := LamAlgebraicNumbersCondition → SubmoduleCondition_13 → StabSubringCondition_3 → StabSubringCondition_2
def IsOpenDifferentiableOnCondition_3 : Prop := IsTranscendenceBasisSubringCondition fun {_ g r _ _ _ _ _ S _} X => ∀ B y, SubmoduleSubringStabData X B y → ∀ (l : subalgebraInProof_3 r ℝ →ₗ[ℝ] ℝ) (χ : subringInProof_9 g r ℝ →ₗ[ℝ] ℝ),
  (∀ x ∈ submoduleMatrix_6 ℝ B, ∀ x' ∈ submoduleMatrix_6 ℝ B, l (bkImpl x x') = 0) → (∀ γ, l (matrixInProof_4 (X.c γ) + bkImpl (matrixInProof_4 (X.b γ)) y) = χ (matrixInProof_4 (X.b γ))) →
    (∀ x ∈ submoduleMatrix_6 ℝ B, χ x = 0) ∧ ∀ p ∈ S, ∀ q ∈ S, l (X.s₂ p.2.1 - X.s₂ q.2.1) = 0 ∧
      l (X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • bkImpl (X.v p.2.1 - X.v q.2.1) y) = 0
def IdealConditionRangeCondition : Prop := U1Impl → LamAlgebraicNumbersCondition → IdealCondition → AnalyticOnNhdMapsToCondition_2 → MvPolynomialSubgroupCondition_9 → DifferentiableOnExpCondition → MvPolynomialSubgroupCondition_6 → SubmoduleCondition_13 → StabSubringCondition_2 → IsOpenDifferentiableOnCondition_3
def IsOpenConvexCondition : Prop := IsTranscendenceBasisSubringCondition fun {_ _ _ _ _ _ _ _ S _} X => ∀ B y, SubmoduleSubringStabData X B y →
  ∀ 𝔫, MonomialTotalDegreeCondition ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∃ v₁ Y L, subringInProof_7 X Y v₁ ∧ SubalgebraEndIdemSupportIdentityData Y 𝔫 B L ∧ ∀ γ, castMatrix ℚ (X.π γ) * v₁ = v₁
def SubringSubalgebraCondition_10 : Prop := MvPolynomialSubgroupCondition_30 → SubmoduleCondition_13 → SubmoduleMatrixCondition_4 → SubringStabCondition → IsOpenDifferentiableOnCondition_3 → IsOpenConvexCondition
def BinaryPolynomialIsAlgClosedCondition : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* submoduleAddSubmonoid g) (b : Γ → subringInProof_9 g r ℚ) c B L, SubringSubalgebraSubmoduleStabData π b c B L →
  ∀ (l : Γ → subalgebraInProof_3 r ℚ →ₗ[ℚ] ℚ) (q : Γ → subringInProof_9 g r ℚ →ₗ[ℚ] subringInProof_9 g r ℚ →ₗ[ℚ] ℚ) (μ : Γ → subringInProof_9 g r ℚ →ₗ[ℚ] ℚ) (m : Γ → ℚ),
    (∀ A, (fun γ => l γ A) ∈ aevalEqZero_4 π) → (∀ x y, (fun γ => q γ x y) ∈ aevalEqZero_4 π) → (∀ x, (fun γ => μ γ x) ∈ aevalEqZero_4 π) →
    m ∈ aevalEqZero_4 π → (∀ γ, l γ (c γ) + q γ (b γ) (b γ) + μ γ (b γ) + m γ = 0) →
    ∀ γ, (∀ A ∈ L, l γ A = 0) ∧ (∀ x ∈ B, q γ x x = 0 ∧ μ γ x = 0) ∧ m γ = 0
def intCard_2 : Prop := TorsionPointsImpl → SubmoduleCondition_39 → BinaryPolynomialIsAlgClosedCondition
def SubmoduleAdjoinCondition : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* submoduleAddSubmonoid g) (b : Γ → subringInProof_9 g r ℚ) c B L, SubringSubalgebraSubmoduleStabData π b c B L →
  ∀ a, SubringIsHomogeneousOneData a → CastMatrixSubmoduleCondition π ℚ a → ∀ x ∈ B, ∀ A ∈ L, ∃ (s : Finset Γ) (t : Γ → ℚ), ∀ Y : matrixSymplecticGroup (g + r) ℚ, LowLieCondition Y →
    analyticAtIdentity 0 a x A * Y - Y * analyticAtIdentity 0 a x A =
      ∑ γ ∈ s, t γ • (mulMembership (castMatrix ℚ (π γ)) (b γ) (c γ) * Y * (mulMembership (castMatrix ℚ (π γ)) (b γ) (c γ))⁻¹ - Y)
def HImageDisjointSubmoduleCondition : Prop := SubringSubalgebraCondition → CharZeroSymplecticGroupCondition → TorsionPointsImpl → BinaryPolynomialIsAlgClosedCondition → SubmoduleAdjoinCondition

end OptimalSubvarieties.UniformizingMaps
