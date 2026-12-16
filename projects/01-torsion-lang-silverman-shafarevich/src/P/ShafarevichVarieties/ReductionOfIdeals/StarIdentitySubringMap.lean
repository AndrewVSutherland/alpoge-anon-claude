import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.ReductionOfIdeals.Filter

namespace ProjectiveVarieties.D

theorem starIdentitySubringMap : SmoothHypersurfacesBGtSummandData → MvPolynomialMatrixInlCondition := fun _ _ _ P h =>
  subIff.starIdentity (Subring.closure {(2 : ℚ)⁻¹}) (Subring.subset_closure (Set.mem_singleton _)) P fun _ _ a b => h _ ⟨a, b⟩

end ProjectiveVarieties.D
