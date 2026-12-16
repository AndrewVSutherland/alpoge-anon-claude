module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition3

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {F : Type} [Field F] {W : WeierstrassCurve F}

open Classical in
private theorem tIdentity_9 (T : AlgebraMapCarrier W) : pointsAlgebraicClosure W 1 T = T := by
  cases T <;> rfl

open Classical in
private theorem mulIdentity_240 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : AlgebraMapCarrier W) : pointsAlgebraicClosure W (σ * τ) T = pointsAlgebraicClosure W σ (pointsAlgebraicClosure W τ T) := by
  cases T <;> rfl

open Classical in
private theorem rangeMembership_13 {p : ℕ} {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W}
    (he : InjectiveRangeCondition W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : pointsAlgebraicClosure W σ (e v) ∈ e.range := by
  refine he.2 _ ?_
  have hvImpl : p • v = 0 := by
    ext i
    simp
  rw [← map_nsmul, ← map_nsmul, hvImpl, map_zero, map_zero]

theorem rangeMembershipMapAdd : NumberFieldWeierstrassCurveCondition_68 := by
  classical
  intro F _ _ W p _ e he
  choose a ha using rangeMembership_13 he
  have hmul (σ τ) (v) : a (σ * τ) v = a σ (a τ v) :=
    he.1 (by rw [ha, mulIdentity_240, ← ha τ, ← ha σ])
  have honeImpl (v) : a 1 v = v := he.1 (by rw [ha, tIdentity_9])
  have haddImpl (σ) (v w) : a σ (v + w) = a σ v + a σ w :=
    he.1 (by rw [map_add, ha, ha, ha, map_add, map_add])
  let l σ : (Fin 2 → ZMod p) →ₗ[ZMod p] Fin 2 → ZMod p :=
    (AddMonoidHom.mk' (a σ) (haddImpl σ)).toZModLinearMap p
  let m : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    { toFun σ := LinearMap.toMatrix' (l σ)
      map_one' := by
        rw [← LinearMap.toMatrix'_id]
        exact congrArg _ (LinearMap.ext honeImpl)
      map_mul' σ τ := by
        rw [← LinearMap.toMatrix'_comp]
        exact congrArg _ (LinearMap.ext (hmul σ τ)) }
  refine ⟨m.toHomUnits, fun σ v => ?_⟩
  change _ = e ((LinearMap.toMatrix' (l σ)).mulVec v)
  rw [LinearMap.toMatrix'_mulVec]
  exact (ha σ v).symm

end Corollaries
