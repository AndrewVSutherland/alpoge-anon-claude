import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.QMemAlgebraMap

set_option autoImplicit false
namespace ProjectiveVarieties

theorem projectiveVarietiesMap_2 : CramerGeneratesSolutionsGlobalData → IsDomainIsNoetherianRingCondition := fun _ _ _ _ _ _ _ _ _ _ q h => IsFractionRingOfIsDomainOfIsTheory.qMemAlgebraMap q h

end ProjectiveVarieties
