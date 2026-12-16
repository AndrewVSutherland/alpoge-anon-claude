import P.ShafarevichVarieties.FlatIntegralModels.CutOutInWeight
import P.ShafarevichVarieties.FlatIntegralModels.SMemEval

set_option autoImplicit false

theorem ProjectiveVarieties.W.projectiveVarietiesSmooth_2 : ProjectiveVarieties.CramerGeneratesSolutionsGlobalData → SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition → ProjectiveVarieties.W.Order := fun o _ _ _ _ _ _ _ _ _ O _ _ m s => ContainsSpecialLinearModelCondition.sMemEval o.sat O m rfl (s.integral _ _)
