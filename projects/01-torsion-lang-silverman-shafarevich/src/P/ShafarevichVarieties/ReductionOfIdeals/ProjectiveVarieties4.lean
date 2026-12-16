import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.ReductionOfIdeals.Large

set_option autoImplicit false
theorem ProjectiveVarieties.D.projectiveVarieties_37 : ProjectiveVarieties.D.SmoothHypersurfacesBGtSummandData → ProjectiveVarieties.D.IsCompactDomainCondition := fun _ _ _ _ _ _ _ φ _ n => (ProjectiveVarieties.D.submoduleMatrix_10.spec φ n).elim fun _ h => ⟨_, _, h⟩
