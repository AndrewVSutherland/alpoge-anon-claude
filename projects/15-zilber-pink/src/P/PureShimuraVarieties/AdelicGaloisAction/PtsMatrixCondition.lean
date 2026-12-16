import P.PureShimuraVarieties.LieLattices.LieTop

set_option autoImplicit false
noncomputable section
namespace PureShimura.Top
open Matrix Lie

def PtsMatrixCondition_2 : Prop := ∀ m (L' : LieLattice m), ∀ J' ∈ pts L', ∀ E' r A (P' : IntermediateFieldMatrixSubmoduleData L' J' E' (r := r) A ⊤) E, FiniteDimensionalStarCondition E' → FiniteDimensionalStarCondition E → E' ≤ E →
  ∃ (n : ℕ) (L : LieLattice n) (φ : Matrix (Fin n) (Fin m) ℤ), RankMatrixCondition L L' φ ∧ matrixInProof_65 φ *ᵥ J' ∈ pts L ∧
    (⊤ ≤ Submodule.span ℚ {v | ∃ (ω : FlipCondition n ℚ) (x : MatrixMvPolynomialCondition m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
      v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
    ∃ P : IntermediateFieldMatrixSubmoduleData L (matrixInProof_65 φ *ᵥ J') E A ⊤, P.FullImpl ∧ P.μ = P'.μ
theorem algebraMapIdentity_23 (h : PtsMatrixCondition_2) : PtsMatrixCondition := fun m L' J' a E' r A P' E b c d =>
  let ⟨n, L, φ, x, y, _, z⟩ := h m L' J' a E' r A P' E b c d
  ⟨n, L, φ, x, y, z⟩
end PureShimura.Top
