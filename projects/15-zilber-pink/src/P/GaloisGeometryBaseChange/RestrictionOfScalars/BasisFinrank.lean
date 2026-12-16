module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.NonemptyOfIsPushforward
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.AevalIdentity
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.EvalIdentityEqPadicValInt
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.SubgroupEquivEqRes

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

theorem basisFinrank_5 (hdegImpl : ∀ A : ArithmeticGaussianGeometry, Nonempty (ArakelovDegree A)) : NumberFieldIsGaloisCondition_4 := by
  intro L _ _ _ A ω
  let b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L :=
    Module.Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) L ω
  have hb : ∀ j, b j = (ω j : L) := fun j =>
    Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) L ω j
  obtain ⟨evalIdentity_4⟩ := NumberFieldBasisFinrankActData.nonempty_of_isPushforward L b A
  obtain ⟨deg⟩ := hdegImpl A
  refine ⟨b, hb, evalIdentity_4, fun S hS => evalIdentity_4.submoduleSystemFinrank S hS, fun U hU => evalIdentity_4.submoduleSystem_3 U hU,
    fun S ε hε => evalIdentity_4.aevalIdentity_16 S ε hε, fun ℓ _ _ _ S a ha => evalIdentity_4.evalIdentityEqPadicValInt_2 ω hb deg ℓ S a ha,
    fun P _ ι => evalIdentity_4.subgroupEquivEqRes ω hb P ι⟩

end ZeroFreeHalfPlane.Field
