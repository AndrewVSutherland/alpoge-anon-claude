import Mathlib
import R.ResolutionOfSingularities.DerivativeIdeals.DerivativeIdealSheafFieldBaseChange
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.FieldBaseChangeCompatibility
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

theorem orderAtLeastLocus_withBoundary_baseChange_eq_preimage (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData) (m : ℕ) :
    orderAtLeastLocus ((T.baseChangeImpl K f).withBoundary E').ideal m =
      (fieldBaseChangeProjection T K f) ⁻¹' orderAtLeastLocus T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : CharZero K := (RingHom.charZero_iff f.injective).mp hV.charZero
  have : AlgebraicGeometry.Smooth T.objSpec := hV.smooth
  exact orderAtLeastLocus_comap_fieldBaseChange T.objSpec (CommRingCat.ofHom f) T.ideal m

end FunctorialResolution
