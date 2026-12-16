import Mathlib
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedPullbackSquare
import R.ResolutionOfSingularities.MonomialPrincipalization.GeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.NonMonomialPartComapOfSameNontrivialBoundary
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderPullbackInvariance
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.ComapSubmodule
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalizationBaseChange
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace MarkedPullbackSquare

variable {T : MarkedIdealWithBoundary.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

theorem smooth_verticalMap (S : MarkedPullbackSquare T g) [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) S.isPullback.flip ‹AlgebraicGeometry.Smooth g›

theorem verticalMap_comp_lowerStructMap (S : MarkedPullbackSquare T g) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (hq : g ≫ T.objSpec = q) :
    S.left ≫ S.objSpec = S.top ≫ q := by
  rw [← S.bottom_structMap, ← hq, ← Category.assoc, S.isPullback.w, Category.assoc]

theorem pullbackOverField_isAdmissible_of_sameNontrivialBoundary (hGeom : MonomialGeometryHypotheses.{u}) (S : MarkedPullbackSquare T g)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (E : List S.topScheme.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (List.map (fun D => D.comap S.left) S.boundary) E)
    (hV : (S.upperTriple k' q E).IsAdmissibleImpl) :
    (S.lowerTriple.pullbackOverField S.topScheme k' (S.top ≫ q) S.left).IsAdmissibleImpl :=
  hGeom.withBoundary_valid (S.upperTriple k' q E) hV
    ((S.lowerTriple.pullbackOverField S.topScheme k' (S.top ≫ q) S.left).boundary) hE.symm

theorem orderAt_comap_verticalMap_le_of_forall_orderAt_le (S : MarkedPullbackSquare T g) (hT : T.IsAdmissibleImpl)
    (hg : OrderAtPullbackInvariant T g)
    (hordImpl : ∀ x : ↥S.baseScheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) (y : ↥S.topScheme) :
    orderAt (S.ideal.comap S.left) y ≤ (S.mult : ℕ∞) :=
  S.orderAt_comap_verticalMap_le hT hg S.ideal _ hordImpl y

end MarkedPullbackSquare

theorem baseChangeCompatible_of_smooth (hG : PrincipalizationGeometryHypotheses.{u}) (τ : ComapIsoInvariance.{u}) (n : ℕ)
    (F GImpl : PrincipalizationAssignment.{u}) (hF : IsOrderReduction (fun d => d ≤ n) F GImpl)
    (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g]
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (hq : g ≫ T.objSpec = q) :
    BaseChangeCompatible τ F n T g T.base q := by
  have hgord : OrderAtPullbackInvariant T g := orderAtPullbackInvariant_of_smooth T hT g
  refine ⟨?_, ?_, ?_, ?_, hgord⟩
  · intro S hordImpl E hE hV hdimS
    have : AlgebraicGeometry.Smooth S.left := MarkedPullbackSquare.smooth_verticalMap S
    exact hF.smooth_pullback S.lowerTriple S.valid (le_trans S.dim_le hdim) hordImpl S.topScheme
      (S.top ≫ q) S.left (MarkedPullbackSquare.verticalMap_comp_lowerStructMap S q hq) E hE hV hdimS
      (fun y => MarkedPullbackSquare.orderAt_comap_verticalMap_le_of_forall_orderAt_le S hT hgord hordImpl y)
  · exact inferInstance
  · intro S hmonImpl E hE hmon'
    have : AlgebraicGeometry.Smooth S.left := MarkedPullbackSquare.smooth_verticalMap S
    exact monomialPrincipalization_isPullbackBlowupSequence_of_smooth hG.monomialInputs τ S.lowerTriple hmonImpl
      S.topScheme (S.top ≫ q) S.left (MarkedPullbackSquare.verticalMap_comp_lowerStructMap S q hq) E hE hmon'
  · intro S E hE hV
    have : AlgebraicGeometry.Smooth S.left := MarkedPullbackSquare.smooth_verticalMap S
    exact hG.nonMonomialPart_comap_of_sameNontrivialBoundary S.lowerTriple S.valid S.topScheme
      (S.top ≫ q) S.left (MarkedPullbackSquare.verticalMap_comp_lowerStructMap S q hq)
      (MarkedPullbackSquare.pullbackOverField_isAdmissible_of_sameNontrivialBoundary hG.monomialInputs S T.base q E hE hV)
      E hE hV

end FunctorialResolution

end
