import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv
import P.ShafarevichVarieties.ProjectiveImmersions.ContinuousOnMemBall

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ProjectiveVarieties.Hodge

theorem finBasisEquivFunL : NormedAddCommGroupNormedSpace_13 := by
  intro n F _ _ _ f y h
  let e := (Module.finBasis ℂ F).equivFunL
  obtain ⟨D, hD, o, m⟩ := eventually_nhds_iff.1 h
  have a : AnalyticAt ℂ (fun x j => e (f x) j) y := AnalyticAt.pi fun j => sourceInProof_2.continuousOnMemBall (fun x => e (f x) j) D o
    (fun x k => (differentiableAt_pi.1 (e.differentiableAt.comp x (hD x k)) j).differentiableWithinAt) y m
  exact ((e.symm.toContinuousLinearMap.analyticAt _).comp a).congr (.of_forall fun x => e.symm_apply_apply (f x))

end ProjectiveVarieties.Hodge
