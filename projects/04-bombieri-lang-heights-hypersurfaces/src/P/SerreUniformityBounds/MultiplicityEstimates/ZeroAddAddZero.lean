module
public import P.SerreUniformityBounds.MultiplicityEstimates.CorollariesCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.ToAffinePointTheory

open scoped Classical

namespace WeierstrassCurveAlgebraicCondition

variable {W : WeierstrassCurve AlgebraicImpl} {σ : AlgebraicImpl ≃ₐ[ℚ] AlgebraicImpl}

theorem toAffineIdentity_16 (hW : W.map (σ : AlgebraicImpl →+* AlgebraicImpl) = W) (x y : AlgebraicImpl) :
    W.toAffine.negY (σ x) (σ y) = σ (W.toAffine.negY x y) := by
  have h := WeierstrassCurve.Affine.map_negY (W' := W.toAffine) (σ : AlgebraicImpl →+* AlgebraicImpl) x y
  rw [show W.toAffine.map (σ : AlgebraicImpl →+* AlgebraicImpl) = W.toAffine from hW] at h
  exact h

theorem toAffineIdentity_24 (hW : W.map (σ : AlgebraicImpl →+* AlgebraicImpl) = W) (x₁ x₂ y₁ y₂ : AlgebraicImpl) :
    W.toAffine.slope (σ x₁) (σ x₂) (σ y₁) (σ y₂) = σ (W.toAffine.slope x₁ x₂ y₁ y₂) := by
  have h := WeierstrassCurve.Affine.map_slope (W := W.toAffine) (σ : AlgebraicImpl →+* AlgebraicImpl) x₁ x₂ y₁ y₂
  rw [show W.toAffine.map (σ : AlgebraicImpl →+* AlgebraicImpl) = W.toAffine from hW] at h
  exact h

theorem toAffineIdentity_26 (hW : W.map (σ : AlgebraicImpl →+* AlgebraicImpl) = W) (x₁ x₂ ℓ : AlgebraicImpl) :
    W.toAffine.addX (σ x₁) (σ x₂) (σ ℓ) = σ (W.toAffine.addX x₁ x₂ ℓ) := by
  have h := WeierstrassCurve.Affine.map_addX (W' := W.toAffine) (σ : AlgebraicImpl →+* AlgebraicImpl) x₁ x₂ ℓ
  rw [show W.toAffine.map (σ : AlgebraicImpl →+* AlgebraicImpl) = W.toAffine from hW] at h
  exact h

theorem toAffineIdentity_21 (hW : W.map (σ : AlgebraicImpl →+* AlgebraicImpl) = W) (x₁ x₂ y₁ ℓ : AlgebraicImpl) :
    W.toAffine.addY (σ x₁) (σ x₂) (σ y₁) (σ ℓ) = σ (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  have h := WeierstrassCurve.Affine.map_addY (W' := W.toAffine) (σ : AlgebraicImpl →+* AlgebraicImpl) x₁ y₁ x₂ ℓ
  rw [show W.toAffine.map (σ : AlgebraicImpl →+* AlgebraicImpl) = W.toAffine from hW] at h
  exact h

end WeierstrassCurveAlgebraicCondition

open WeierstrassCurveAlgebraicCondition WeierstrassCurve.Affine in
theorem zeroAddAddZero : WeierstrassCurveAlgebraicCondition := by
  intro W σ hW P Q P' Q' hP hQ
  rcases hP with ⟨rfl, rfl⟩ | ⟨x₁, y₁, h₁, h₁', rfl, rfl⟩
  · simpa only [zero_add] using hQ
  rcases hQ with ⟨rfl, rfl⟩ | ⟨x₂, y₂, h₂, h₂', rfl, rfl⟩
  · simp only [add_zero]
    exact Or.inr ⟨x₁, y₁, h₁, h₁', rfl, rfl⟩
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · refine Or.inl ⟨Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq (by rw [hxy.1]) ?_⟩
    rw [hxy.2, toAffineIdentity_16 hW]
  · have hxy' : ¬(σ x₁ = σ x₂ ∧ σ y₁ = W.toAffine.negY (σ x₂) (σ y₂)) := by
      rintro ⟨hx, hy⟩
      rw [toAffineIdentity_16 hW] at hy
      exact hxy ⟨σ.injective hx, σ.injective hy⟩
    have hN : W.toAffine.Nonsingular (σ (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)))
        (σ (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂))) := by
      rw [← toAffineIdentity_26 hW, ← toAffineIdentity_21 hW, ← toAffineIdentity_24 hW]
      exact nonsingular_add h₁' h₂' hxy'
    refine Or.inr ⟨_, _, _, hN, Point.add_some hxy, ?_⟩
    rw [Point.add_some hxy']
    simp only [Point.some.injEq]
    rw [toAffineIdentity_24 hW, toAffineIdentity_26 hW, toAffineIdentity_21 hW]
    exact ⟨rfl, rfl⟩

end Corollaries.EllipticTranscendence.ToAffinePointTheory
