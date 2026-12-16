module

public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.CorollariesCondition

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open WeierstrassCurve

theorem toAlgebraAlgebraicClosure_2 : CorollariesCondition_298 := by
  classical
  intro hmapImpl C hC F _ _ W p T ρ hΔ hp hp3 hT hρ σ
  let := σ.toAlgebra
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hT' : addOrderOf (Affine.Point.map (W' := W) ι T) = p := by
    rw [addOrderOf_injective _ (Affine.Point.map_injective (W' := W) (f := ι)), hT]
  have hValueNeZero_15 : (W.baseChange ℂ).Δ ≠ 0 := by
    rw [baseChange, map_Δ]
    exact (map_ne_zero_iff _ σ.injective).2 hΔ
  have infinitePlaceInProof_41 : icoTwoCubic (W.baseChange ℂ) p (Affine.Point.map (W' := W) ι T) = σ ρ := by
    rw [hmapImpl F (AlgebraicClosure F) ℂ W ι p T, ← hρ, ι.commutes]
    rfl
  have hj : (W.baseChange ℂ).c₄ ^ 3 / (W.baseChange ℂ).Δ = σ (jInv W) := by
    rw [baseChange, map_c₄, map_Δ, jInv, map_div₀, map_pow]
    rfl
  have := hC (W.baseChange ℂ) p _ hValueNeZero_15 hp hp3 hT'
  rwa [hj, infinitePlaceInProof_41] at this

end Corollaries.WeierstrassCurveBaseChangeTheory
