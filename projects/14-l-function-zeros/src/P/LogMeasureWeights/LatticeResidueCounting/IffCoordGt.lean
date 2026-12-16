module
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem iffCoordGt {Γ : Type} [Fintype Γ] {E₁ E₂ : MixedSampleSpace → Γ} :
    (IsUniformLocal fun ω α => ![E₁, E₂] α ω) ↔ IsUniformLocal (pairVariables E₁ E₂) :=
  coordGt_2

end ZeroFreeHalfPlane
