module
public import P.GaloisReductionEstimates.LiftingModels.Surjective

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem iffCoordGt {Γ : Type} [Fintype Γ] {E₁ E₂ : MixedSampleSpace → Γ} :
    (IsUniformLocal fun ω α => ![E₁, E₂] α ω) ↔ IsUniformLocal (pairVariables E₁ E₂) :=
  coordGt_2

end ZeroFreeHalfPlane
