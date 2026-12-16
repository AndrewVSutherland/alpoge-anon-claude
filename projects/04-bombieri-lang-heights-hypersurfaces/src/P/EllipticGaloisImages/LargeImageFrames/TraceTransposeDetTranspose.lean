module
public import P.EllipticGaloisImages.LargeImageFrames.AlgebraicClosureZMod

@[expose] public section

namespace Corollaries.LargeModPImage

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

theorem traceTransposeDetTranspose {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve F} {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W} (he : InjectiveRangeCondition W p e)
    {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (htrImpl : J.trace = 0) (hJImpl : ∀ a : ZMod p, a ^ 2 + J.det ≠ 0)
    (h : ∀ g ∈ (algebraicClosureZMod_2 he).range, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * g ∨ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * g)) :
    CorollariesCondition_9 W p := by
  refine ⟨e, Jᵀ, he, ⟨by rw [trace_transpose]; exact htrImpl, fun a => by rw [det_transpose]; exact hJImpl a⟩,
    fun σ => ?_⟩
  have key : ∀ a b, pointsAlgebraicClosure W σ (e a) = e b →
      b = (algebraicClosureZMod_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ a := fun a b hab =>
    he.1 (hab.symm.trans (matrixIdentity_318 he σ a))
  rcases h _ (MonoidHom.mem_range.mpr ⟨σ, rfl⟩) with hc | hc
  · refine ⟨1, fun a b hab => ?_⟩
    rw [key a b hab, vecMul_transpose, vecMul_transpose, matrixIdentity_318 he, mulVec_mulVec, hc,
      ← mulVec_mulVec]
    simp
  · refine ⟨-1, fun a b hab => ?_⟩
    rw [key a b hab, vecMul_transpose, vecMul_transpose, matrixIdentity_318 he, mulVec_mulVec, hc,
      neg_mulVec, ← mulVec_mulVec, map_neg]
    simp

end Corollaries.LargeModPImage
