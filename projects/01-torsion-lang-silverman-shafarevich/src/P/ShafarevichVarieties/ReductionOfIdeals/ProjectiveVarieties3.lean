import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.AlternantForms.RangeEqIdeal3

set_option autoImplicit false
theorem ProjectiveVarieties.D.projectiveVarieties_39 : ProjectiveVarieties.D.SmoothHypersurfacesBGtSummandData → ProjectiveVarieties.D.CharZeroAevalCondition_2 := fun o _ _ _ _ _ _ _ _ _ _ h => h.trans.elim fun _ => ProjectiveVarieties.D.GrpOverDetCondition.rangeEqIdeal o.aevalInProof o.smoothHypersurfaces
