module
public import P.DiophantineApplications.CrossRatioHeights.NumberFieldFinrankCondition
public import P.DiophantineApplications.CrossRatioHeights.PiFinsetIcc

@[expose] public section

namespace Arithmetic.PreperiodicPoints

open NumberField Module

theorem logHeightIdentity_7 : NumberFieldFinrankCondition_21 := by
  intro d J
  obtain ⟨k, hk⟩ := Arithmetic.V.BoundedDegreeImpl.maxExp d J
  refine ⟨k, fun F _ _ hF => ?_⟩
  obtain ⟨hfin, hcard⟩ := hk F hF
  rw [← hfin.cast_ncard_eq]
  exact_mod_cast hcard

end Arithmetic.PreperiodicPoints
