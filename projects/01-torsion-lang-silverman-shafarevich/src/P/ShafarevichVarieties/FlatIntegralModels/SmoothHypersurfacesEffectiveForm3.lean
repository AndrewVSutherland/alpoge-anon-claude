import P.ShafarevichVarieties.FlatIntegralModels.CutOutInWeight
import P.ShafarevichVarieties.FlatIntegralModels.PolynomialMvPolynomial

set_option autoImplicit false

namespace ProjectiveVarieties.W

theorem smoothHypersurfacesEffectiveForm_4 : CramerGeneratesSolutionsGlobalData → SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition → CharZeroValuationSubringCondition_2 := by
  intro _ _ N c D K L _ _ _ _ O ξ κ I t x χ hI hom algebraicIndependentElim int hYIdentity hNatDegreeLeD polynomialAeval_28 sep
  exact IsOpenConvexCondition.algebraMapMemEval N c D K L O ξ κ I t _ IsLocalRing.residue_surjective x (Set.image_eq_range ξ _) χ hI hom algebraicIndependentElim int hYIdentity hNatDegreeLeD polynomialAeval_28 sep

end ProjectiveVarieties.W
