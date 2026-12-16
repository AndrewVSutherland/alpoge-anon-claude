import P.ShafarevichVarieties.FlatIntegralModels.CutOutInWeight
import P.ShafarevichVarieties.FlatIntegralModels.SMemEval
import P.ShafarevichVarieties.FlatIntegralModels.Den

set_option autoImplicit false

theorem ProjectiveVarieties.W.projectiveVarietiesSmooth_3 : ProjectiveVarieties.CramerGeneratesSolutionsGlobalData → SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition → ProjectiveVarieties.IsLocalRingIsHomogeneousCondition → ProjectiveVarieties.W.Order → ProjectiveVarieties.W.IsHomogeneousGenCondition_2 := fun o _ _ ord N n d a b K _ _ O I v m s _ G _ h smImpl e => by
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨p, f, p', r⟩ := ord N n d a b K O I v m s π ir
  exact InstIsAlgClosureRestrictNormalHomTheory.sMemEval o.sat o.gen o.cramer o.globalInProof_5 o.closure O m (ContainsSpecialLinearModelCondition.isPrimeIdentity o.sat m) rfl ir p f p' r G h smImpl e
