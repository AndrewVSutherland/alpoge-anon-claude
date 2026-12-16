import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.DisjointUnionOfOpens
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

namespace MaxContactCoverData

theorem surjective_coverMap (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (h : ∃ D : MaxContactReduction.FiniteOpenCoverWithIdeals T,
      MaxContactReduction.IsMaxContactCover T D hvImpl.locallyOfFiniteType (schemeIdealSheafData T hvImpl) (tunedMult T)) :
    Surjective (coverMapImpl T hvImpl) := by
  have hc := (isMaxContactCover_chosenCoverData T hvImpl h).covers
  rw [coverMap_eq_sigmaOpensDesc]
  exact surjective_sigmaOpensDesc T.scheme (chosenCoverData T hvImpl).opensImpl hc

end MaxContactCoverData

end FunctorialResolution
