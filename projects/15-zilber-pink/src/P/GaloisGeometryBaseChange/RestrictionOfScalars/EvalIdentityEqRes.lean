module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.NumberFieldIsGaloisCondition
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace NumberFieldBasisFinrankActData
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticGaussianGeometry} (evalIdentity_4 : NumberFieldBasisFinrankActData L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* AlgebraicClosureZMod P)

theorem evalIdentityEqRes (g : renamingGroup MixedAlphabetIndex) (S : evalIdentity_4.W.M.Sub κ) :
    evalIdentity_4.resSub ω ι ((evalIdentity_4.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (evalIdentity_4.resSub ω ι S) := by
  simp only [NumberFieldBasisFinrankActData.resSub]
  rw [evalIdentity_4.eqvInProof_3, A.red_act, ((A.res P).act.hom g).app_map]

end NumberFieldBasisFinrankActData

end ZeroFreeHalfPlane.Field
