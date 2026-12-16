import P.MixedShimuraVarieties.MixedSiegelBounds.SubmoduleSpanCondition
import P.MixedShimuraVarieties.MixedLieSubalgebras.CanonicalHeights

set_option autoImplicit false
namespace OptimalSubvarieties.ThetaGaloisOrbits
theorem matrixConsSubring (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) (wt : kroneckerMapTraceEnd) (h0 : submoduleField) (idealIdentity : MixedSiegelBounds.SubringSubCondition_2) (al : InfinitePlaceSpecCondition 8) (recInProof_15 : InfinitePlaceClosedCondition_4 8) :
    MixedSiegelBounds.SubringSubCondition_7 :=
  idealMembershipMatrixCons G l b.conjInProof wt h0 (fun g M lv => ⟨_, _, (idealIdentity g M (lv.mono (by norm_num) le_rfl)).good⟩) al recInProof_15 (algebraMapIdentity_48 G l b idealIdentity) (starIdentityLie l)
end OptimalSubvarieties.ThetaGaloisOrbits
