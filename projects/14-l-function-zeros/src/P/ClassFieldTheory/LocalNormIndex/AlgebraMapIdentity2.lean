import Mathlib
import P.ClassFieldTheory.LocalNormIndex.ArithmeticAction
import P.ClassFieldTheory.LocalNormIndex.ArithmeticActionIdentity

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace LocalImpl

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem algebraMapIdentity_266 [FiniteDimensional K M] [IsGalois K M] (y : M) :
    idealEqLog K M F (1 ⊗ₜ[K] y) = algebraMap F (F ⊗[K] M) (algebraMap K F (Algebra.norm K y)) := by
  classical
  have h1 : ∀ τ : M ≃ₐ[K] M, arithmeticActionImpl K M F τ (1 ⊗ₜ[K] y) =
      Algebra.TensorProduct.includeRight (R := K) (A := F) (τ y) := by
    intro τ
    simp [arithmeticActionImpl, Algebra.TensorProduct.includeRight_apply]
  unfold idealEqLog
  rw [Finset.prod_congr rfl (fun τ _ => h1 τ), ← map_prod,
    ← Algebra.norm_eq_prod_automorphisms, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K F (F ⊗[K] M)]

end LocalImpl

end NormIndex

end ArtinReciprocity

end DeductionImpl
