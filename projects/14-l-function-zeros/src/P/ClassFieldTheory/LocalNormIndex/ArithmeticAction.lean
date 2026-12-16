import Mathlib

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace LocalImpl

open scoped TensorProduct

variable (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

noncomputable def arithmeticActionImpl (τ : M ≃ₐ[K] M) : F ⊗[K] M →ₐ[F] F ⊗[K] M :=
  Algebra.TensorProduct.map (AlgHom.id F F) τ.toAlgHom

noncomputable def unitsArithmeticAction (τ : M ≃ₐ[K] M) : (F ⊗[K] M)ˣ →* (F ⊗[K] M)ˣ :=
  Units.map (arithmeticActionImpl K M F τ).toMonoidHom

noncomputable def idealEqLog [FiniteDimensional K M] (x : F ⊗[K] M) : F ⊗[K] M :=
  ∏ τ : M ≃ₐ[K] M, arithmeticActionImpl K M F τ x

end LocalImpl

end NormIndex

end ArtinReciprocity

end DeductionImpl
