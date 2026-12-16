import P.EffectiveAbelianVarieties.EtaleCoordinates.MatrixLinearIndependentConditionConst
import P.EffectiveAbelianVarieties.EtaleCoordinates.ExistsSpecIdentityProper
import P.EffectiveAbelianVarieties.EtaleCoordinates.ExistsGrpObjGrp
import P.EffectiveAbelianVarieties.EtaleCoordinates.Constants
import P.EffectiveAbelianVarieties.EtaleCoordinates.AlgebraMapLocalization

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField CategoryTheory

theorem lawIsLocalRing : NumberFieldIrreducibleCondition := by
  intro K _ A w ι _ c π hπ law
  have : Finite (IsLocalRing.ResidueField (localRingImpl w)) := by
    rw [localRingImpl, ← w.valuationSubringAtPrime_eq_valuationSubring]
    exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (w.valuationSubringAtPrime K)).toEquiv
  obtain ⟨G, j, h⟩ := existsOverSpec c (localRingImpl w)
  obtain ⟨d, hd⟩ := h.existsSpecIdentityProper law
  obtain ⟨_, k⟩ := h.existsGrpObjGrp hd
  exact ⟨Grp.mk G, h.proper, h.algebraMapLocalization (h.isReducedPullback hπ law), k⟩

end ExplicitAbelianVarieties
