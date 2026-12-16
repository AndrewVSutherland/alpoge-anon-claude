import P.TranscendenceValuations.SmoothHypersurfaceCharts.FieldsAtlasGermToFrameData
import P.TranscendenceValuations.SmoothHypersurfaceCharts.IsUnitIffEval

set_option autoImplicit false
namespace ProjectiveVarieties.K
theorem submoduleValuationIffMap : SmoothHypersurfacesProjectiveData → SubmoduleAckMembershipCondition := fun o Ω _ _ _ _ _ _ _ _ _ _ _ _ _ y μ _ tb isHomogeneousIdentity _ rangeLeStar factorialBoundIdentity =>
  ⟨NonemptyOfPosSInfCsInfSingletonTheory.isUnitIffEval Ω y μ, NonemptyOfPosSInfCsInfSingletonTheory.linearIndependentEqInl o.submoduleInProof_192 o.vEqZero o.valuationIff o.uniformBounds o.uniformBounds_2 o.uniformBounds_4 tb isHomogeneousIdentity rangeLeStar.2.1 factorialBoundIdentity, NonemptyOfPosSInfCsInfSingletonTheory.ackMembershipIdentity_3 rangeLeStar.2.1, fun _ _ _ _ _ _ h => if_pos h⟩
end ProjectiveVarieties.K
