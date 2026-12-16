module
public import P.FaltingsHeightBounds.ThetaUniformization.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open CategoryTheory AlgebraicGeometry

namespace AbelianVariety

variable {F : Type} [Field F]

private def linearMapToContinuousLinearMap_5 (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (N.mulVecLin ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))

private theorem isOpenInclusion_2 (hD : AbelianVarietyToOverCondition) (A : AbelianVariety F)
    (σ : F →+* ℂ) {U₀ : A.toOver.left.Opens} (t : Fin A.dim → Γ(A.toOver.left, U₀))
    (u : (Fin A.dim → ℂ) →+ A.points σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ)
    (hM : 0 < M) (hu : AbelianVarietyToOverOpensToOverData t u) (hN : N.det ≠ 0) (f : A.functionField)
    (V₀ : Set (Fin A.dim → ℂ)) (locInl : IsOpen V₀) (hNeInProof : V₀.Nonempty) :
    ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      DifferentiableOn ℂ h V ∧ A.ToOverOpensCondition (A.levelMapImpl u N M) f h V := by
  obtain ⟨W, hxW, s, hs⟩ := A.toOver.left.presheaf.exists_germ_eq f
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  set L := linearMapToContinuousLinearMap_5 A.dim N M
  refine ⟨fun z ↦ sectionValue (Additive.toMul (A.levelMapImpl u N M z)).left W s,
    V₀ ∩ {z | ⊤ ≤ (Additive.toMul (A.levelMapImpl u N M z)).left ⁻¹ᵁ W}, Set.inter_subset_left,
    locInl.inter ((hu.subalgebraBall W s).1.preimage L.continuous), ?_, ?_, ?_⟩
  · obtain ⟨z, hz, hzWImpl⟩ := hD F A σ U₀ t u N M hM hu hN W this V₀ locInl hNeInProof
    exact ⟨z, hz, hzWImpl⟩
  · exact ((hu.subalgebraBall W s).2.comp L.differentiableOn (fun z hz ↦ hz)).mono
      Set.inter_subset_right
  · exact ⟨W, inferInstance, s, hs, fun z hz ↦ ⟨hz.2, rfl⟩⟩

end AbelianVariety

theorem abelianVariety_3 : ArithmeticAbelianHeightsCondition_203 := by
  intro hD F _ A σ U t u N M hM hu hN f V₀ locInl hNeInProof
  exact A.isOpenInclusion_2 hD σ t u N M hM hu hN f V₀ locInl hNeInProof

end Arithmetic.AbelianHeights
