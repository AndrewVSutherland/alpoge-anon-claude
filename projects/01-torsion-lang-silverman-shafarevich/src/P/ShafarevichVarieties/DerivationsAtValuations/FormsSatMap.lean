import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.Forms

set_option autoImplicit false

namespace ProjectiveVarieties

theorem formsSatMap : CramerGeneratesSolutionsGlobalData → CharZeroTrdegCondition_3 := fun o _ _ E _ _ _ _ _ z hn hz => by
  obtain ⟨d, q, G, hG, hS⟩ := IffSplitSurjectionSubOneDvdPowSubTheory.formsImpl (E := E) z 0 (hz 0).1
  exact ⟨d, q, G, IffSplitSurjectionSubOneDvdPowSubTheory.evalEqZero_3 o.sat o.gen o.adjoinEqTop_2 o.smoothHypersurfaces o.derive z hn hz G hG hS,
    fun h => (hz 0).1 (congrFun h 0), hS⟩

end ProjectiveVarieties
