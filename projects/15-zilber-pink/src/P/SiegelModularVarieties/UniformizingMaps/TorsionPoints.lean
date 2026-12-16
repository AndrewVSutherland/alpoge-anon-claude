import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.Lift
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def aevalEqZero_4 {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* submoduleAddSubmonoid g) : Subalgebra ℚ (Γ → ℚ) :=
  Algebra.adjoin ℚ (Set.range fun (x : nonUnitalSubalgebra g × nonUnitalSubalgebra g) γ => ((π γ).1 x.1 x.2 : ℚ))
def CastMatrixCondition {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* submoduleAddSubmonoid g) : Prop := ∀ 𝓕 : Set (Γ → ℚ), 𝓕.Finite → 𝓕 ⊆ aevalEqZero_4 π →
  ∃ (s : Finset Γ) (t : Γ → ℚ), ∑ δ ∈ s, t δ = 1 ∧ ∀ f ∈ 𝓕, ∀ γ, ∑ δ ∈ s, t δ * f (γ * δ) = ∑ δ ∈ s, t δ * f δ
def CastMatrixSubmoduleCondition {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* submoduleAddSubmonoid g) (R : Type) [Field R] (a : matrixSymplecticGroup g R) : Prop :=
  ∃ (s : Finset Γ) (t : Γ → R), a = ∑ γ ∈ s, t γ • (castMatrix R (π γ) - 1) ∧
    ∀ b : matrixSymplecticGroup g R, a * b - b * a = ∑ γ ∈ s, t γ • (castMatrixMatrix R (π γ) b - b)
def matrixCardIdentity {g : ℕ} (v : submoduleInProof_9 g) : matrixSymplecticGroup g ℝ := -(Matrix.J (Fin g) ℝ * castAddNatAdd v)
def cardIdentity_2 {p : Type} (A : Matrix p p ℤ) : Matrix p p ℝ := A.map (Int.cast : ℤ → ℝ)

def ArithmeticUnivCondition : Prop := ∀ g : ℕ, (∃ R : MatrixMatrixMvPolynomialSymData g (nonUnitalSubalgebra g), (∀ γ, R.ρ γ = γ.1) ∧ (∀ a, R.matrixInProof_114 a = a) ∧ ∀ v, matrixMvPolynomial_6 R.Hp (castAddNatAdd v) = matrixCardIdentity v) ∧
  ∃ R : MatrixMatrixMvPolynomialSymData g Unit, (∀ γ, R.ρ γ = 1) ∧ ∀ a, R.matrixInProof_114 a = 0
def IdealConditionFromBlocksCondition : Prop := U1Impl → LamAlgebraicNumbersCondition → IdealCondition → SubmoduleIdealConditionCondition → ArithmeticUnivCondition
def AffineHeightInlIdentityCondition : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] (R : MatrixMatrixMvPolynomialSymData g p),
  (∀ R' : MatrixMatrixMvPolynomialSymData g q, (∃ Z : MatrixMatrixMvPolynomialSymData g (p ⊕ q), (∀ γ, Z.ρ γ = fromBlocks (R.ρ γ) 0 0 (R'.ρ γ)) ∧
      ∀ a, Z.matrixInProof_114 a = fromBlocks (R.matrixInProof_114 a) 0 0 (R'.matrixInProof_114 a)) ∧
    ∃ Z : MatrixMatrixMvPolynomialSymData g (p × q), ∀ γ, Z.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R'.ρ γ)) ∧
  ∃ Z : MatrixMatrixMvPolynomialSymData g (p × q), (∀ γ, Z.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧ (∀ a, Z.matrixInProof_114 a = blockDiagonal fun _ => R.matrixInProof_114 a) ∧
    ∀ A, matrixMvPolynomial_6 Z.Hp A = blockDiagonal fun _ => matrixMvPolynomial_6 R.Hp A
def SubIffHscalarCondition : Prop := IdealCondition → AffineHeightInlIdentityCondition
def PrimrecSubringCondition : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* submoduleAddSubmonoid g) (𝓕 : Set (Γ → ℚ)), 𝓕.Finite → 𝓕 ⊆ aevalEqZero_4 π →
  ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (R : MatrixMatrixMvPolynomialSymData g p), ∀ f ∈ 𝓕, ∃ a : p → p → ℚ,
    ∀ γ, f γ = ∑ i, ∑ j, a i j * (R.ρ (π γ) i j : ℚ)
def MvPolynomialSubgroupCondition_47 : Prop := ArithmeticUnivCondition → AffineHeightInlIdentityCondition → PrimrecSubringCondition
def MvPolynomialSubgroupCondition_6 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
  (Γ : Subgroup (submoduleAddSubmonoid G)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsPreconnected S → ∀ φ : inrIdentitySubmodule G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → inrIdentitySubmodule G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def LiftExpConditionCondition : Prop := AddSubgroupCardCondition → MvPolynomialSubgroupCondition_6
def SSImpl : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
  (Γ : Subgroup (submoduleAddSubmonoid G)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S → ∀ (g : ℕ) (X : PderivGtCondition S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : MatrixMatrixMvPolynomialSymData g p) (K : Submodule ℚ (p → ℚ)),
    (∀ γ : Γ, ∀ x ∈ K, (R.ρ (X.π γ)).map (Int.cast : ℤ → ℚ) *ᵥ x ∈ K) → ∃ P : Matrix p p ℝ, P * P = P ∧
      (∀ y, P *ᵥ y = y ↔ y ∈ Submodule.span ℝ ((fun (x : p → ℚ) i => (x i : ℝ)) '' (K : Set (p → ℚ)))) ∧
      (∀ q ∈ S, (matrixMvPolynomial_6 R.Hp (castAddNatAdd (X.pr q.2.1)) * P).IsSymm) ∧ ∀ γ : Γ, P * cardIdentity_2 (R.ρ (X.π γ)) = cardIdentity_2 (R.ρ (X.π γ)) * P
def AlgebrConditionCondition : Prop := U1Impl → U2Impl → IdealCondition → NormedAddCommGroupNormedSpace_3 → IntermediateFieldSubgroupEquiv → MvPolynomialSubgroupCondition_6 → SSImpl
def MvPolynomialSubgroupCondition_30 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
  (Γ : Subgroup (submoduleAddSubmonoid G)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S → ∀ (g : ℕ) (X : PderivGtCondition S Γ g), CastMatrixCondition X.π
def MvPolynomialSubgroupCondition_46 : Prop := AffineHeightInlIdentityCondition → PrimrecSubringCondition → SSImpl → MvPolynomialSubgroupCondition_30
def MvPolynomialSubgroupCondition_37 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
  (Γ : Subgroup (submoduleAddSubmonoid G)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S → ∀ (g : ℕ) (X : PderivGtCondition S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : MatrixMatrixMvPolynomialSymData g p), ∀ q ∈ S, ∀ q' ∈ S, R.matrixInProof_114 (castAddNatAdd (X.pr q.2.1) - castAddNatAdd (X.pr q'.2.1)) ∈
      Submodule.span ℝ (Set.range fun γ : Γ => cardIdentity_2 (R.ρ (X.π γ)) - 1)
def SubmoduleConditionMvPolynomial : Prop := ArithmeticUnivCondition → AffineHeightInlIdentityCondition → IntermediateFieldSubgroupEquiv → MvPolynomialSubgroupCondition_37
def SubmoduleCondition_13 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
  (Γ : Subgroup (submoduleAddSubmonoid G)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S → ∀ (g : ℕ) (X : PderivGtCondition S Γ g),
    (∀ q ∈ S, ∀ q' ∈ S, CastMatrixSubmoduleCondition X.π ℝ (castAddNatAdd (X.pr q.2.1) - castAddNatAdd (X.pr q'.2.1))) ∧
    ∀ 𝔫, MonomialTotalDegreeCondition ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → ∀ a ∈ 𝔫, CastMatrixSubmoduleCondition X.π ℚ a
def SubmoduleConditionTorsionPoints : Prop := MatrixIdealConditionCondition → ArithmeticUnivCondition → AffineHeightInlIdentityCondition → IsOpenIsConnectedCondition_3 → MvPolynomialSubgroupCondition_37 → SubmoduleCondition_13
def TorsionPointsImpl : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* submoduleAddSubmonoid g), ∀ f ∈ aevalEqZero_4 π, (fun γ => f γ⁻¹) ∈ aevalEqZero_4 π ∧
  (∀ δ δ', (fun γ => f (δ * γ * δ')) ∈ aevalEqZero_4 π) ∧ ∃ (n : ℕ) (u w : Fin n → Γ → ℚ),
    (∀ k, u k ∈ aevalEqZero_4 π ∧ w k ∈ aevalEqZero_4 π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ
def SubmoduleCondition_39 : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* submoduleAddSubmonoid g) (𝒩 : Submodule ℚ (Γ → ℚ)) (ι : Type) [Fintype ι]
  (m t : ι → Γ → ℚ), (∀ f ∈ aevalEqZero_4 π, ∀ n ∈ 𝒩, f * n ∈ 𝒩) → (∀ n ∈ 𝒩, ∀ δ, (fun γ => n (γ * δ)) ∈ 𝒩) →
    (∀ a, m a ∈ aevalEqZero_4 π ∧ ∀ δ, (fun γ => t a (γ * δ) - t a γ) ∈ 𝒩) → (fun γ => ∑ a, m a γ * t a γ) ∈ 𝒩 →
    ∀ δ, (fun γ => ∑ a, m a δ * t a γ) ∈ 𝒩
def TorsionPointsSubmoduleCondition_2 : Prop := TorsionPointsImpl → SubmoduleCondition_39
def MvPolynomialSubgroupCondition_33 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
  (Γ : Subgroup (submoduleAddSubmonoid G)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S → ∀ (g : ℕ) (X : PderivGtCondition S Γ g) 𝔫,
    MonomialTotalDegreeCondition ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → (∀ a ∈ 𝔫, a ∈ singleIdentity_5 (𝔫 : Set (matrixSymplecticGroup g ℚ))) ∧
      ∀ γ : Γ, ∀ a ∈ 𝔫, castMatrixMatrix ℚ (X.π γ) a ∈ 𝔫
def IdealConditionCondition_3 : Prop := LamAlgebraicNumbersCondition → IdealCondition → LieSubalgebraSubmoduleCondition → BallEncardCondition → MvPolynomialSubgroupCondition_20 → MvPolynomialSubgroupCondition_33

end OptimalSubvarieties.UniformizingMaps
