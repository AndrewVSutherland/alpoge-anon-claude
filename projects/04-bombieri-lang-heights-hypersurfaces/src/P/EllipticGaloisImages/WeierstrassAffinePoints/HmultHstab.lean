module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition3

@[expose] public section

namespace Corollaries

open WeierstrassCurve

theorem hmultHstab : CorollariesCondition_349 := by
  classical
  intro hmapImpl hmult F _ _ W p T hp hT hstab
  have : IsGalois F (AlgebraicClosure F) := IsAlgClosure.isGalois F (AlgebraicClosure F)
  have hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (icoTwoCubic (W.baseChange (AlgebraicClosure F)) p T) =
        icoTwoCubic (W.baseChange (AlgebraicClosure F)) p T := by
    intro σ
    have hordImpl : addOrderOf (pointsAlgebraicClosure W σ T) = p := by
      rw [addOrderOf_injective _ (Affine.Point.map_injective _) T, hT]
    exact (hmapImpl F _ _ W σ.toAlgHom p T).symm.trans (hmult _ _ p _ _ hp hT hordImpl (hstab σ))
  exact IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr hfix)

end Corollaries
