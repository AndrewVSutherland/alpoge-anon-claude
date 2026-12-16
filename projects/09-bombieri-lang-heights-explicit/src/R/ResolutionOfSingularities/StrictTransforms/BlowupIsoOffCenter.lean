import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothOfIsEmpty
import R.BlowupsOfSchemes.BlowupSequences.BlowupOpenCover
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace FunctorialResolution

theorem comapEqTop_2 {X : Scheme.{u}} (Z : X.IdealSheafData) :
    Z.comap (Scheme.Opens.ι Z.support.compl) = ⊤ := by
  refine comap_eq_top_of_notMem_support _ Z fun x => ?_
  show x.1 ∉ Z.support
  exact x.2

theorem blowupIsIsoOffCenter : BlowupIsIsoOffCenter.{u} := by
  intro X X' π Z h
  have h1 := h.restrictImpl Z.support.compl
  rw [comapEqTop_2 Z] at h1
  exact h1.isIso_of_top

end FunctorialResolution
