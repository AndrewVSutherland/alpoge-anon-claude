import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3
import P.ShafarevichVarieties.JacobianCriterion.Ext

set_option autoImplicit false
namespace ProjectiveVarieties

theorem genAlgebraMapMap : SubringGenCondition → LeadInlCarrier := fun gb N A E J _ _ _ _ _ _ G d hd => by
  obtain ⟨-, a, -, b⟩ := gb N A J G
  obtain ⟨u, n, u0, h⟩ := FiniteOfPartiallyWellOrderedOnTheory.rangeEqIdeal (gen G) (a d hd).1
  refine ⟨u, u0, fun L _ φ hφ k => ?_⟩
  rw [(b L φ).1, (b E (algebraMap A E)).1]
  exact (h L φ hφ k).trans (h E (algebraMap A E) ((map_ne_zero_iff _ (IsFractionRing.injective A E)).2 u0) k).symm

end ProjectiveVarieties
