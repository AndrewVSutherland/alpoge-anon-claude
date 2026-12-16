import Mathlib
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.ResolutionOfSingularities.MonomialPrincipalization.LocallyMonomial
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialCenterSmoothPullback
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace MonomialCenter

theorem IsComponentCompatiblePullback.of_flatImpl (hGeom : MonomialGeometryHypotheses.{u}) (T : MarkedIdealWithBoundary.{u})
    (hT : T.IsAdmissibleImpl) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.pullbackOverField Y k' q g).IsAdmissibleImpl)
    (hordImpl : ∀ (A : T.scheme.IdealSheafData) (y : ↥Y), orderAt (A.comap g) y = orderAt A (g y)) :
    IsComponentCompatiblePullback T Y k' q g := by
  refine ⟨?_, ?_, ?_, hordImpl⟩
  · exact fun J 𝒞 h𝒞 hopImpl => hGeom.mapsToEqComponentUnionIdeal T hT Y k' q g hT' J 𝒞 h𝒞 hopImpl
  · exact fun J => hGeom.existsIntersectionComponentsBoundary T hT Y k' q g hT' J
  · exact fun J => hGeom.existsIntersectionComponentsPullback T hT Y k' q g hT' J

theorem IsComponentCompatiblePullback.isComponentCompatiblePullbackBase (hGeom : MonomialGeometryHypotheses.{u}) (T : MarkedIdealWithBoundary.{u})
    (hT : T.IsAdmissibleImpl) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth g] (_hq : g ≫ T.objSpec = q)
    (hT' : (T.pullbackAlong Y q g).IsAdmissibleImpl) :
    IsComponentCompatiblePullback T Y T.base q g := by
  have : AlgebraicGeometry.Flat g := inferInstance
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.objSpec := hT.smooth
  have hvalImpl : (T.pullbackOverField Y T.base q g).IsAdmissibleImpl := by
    rw [MarkedIdealWithBoundary.pullbackOverField_eq_pullbackAlong]
    exact hT'
  refine IsComponentCompatiblePullback.of_flatImpl hGeom T hT Y T.base q g hvalImpl ?_
  intro A y
  exact orderAt_comap T.base T.objSpec g A y

theorem hGeomHT (hGeom : MonomialGeometryHypotheses.{u}) :
    MarkedIdealWithBoundaryIsLocally.{u} := by
  refine hTAlgebraicGeometry hGeom ?_
  intro T hT Y q h hsmImpl hq hT'
  have : AlgebraicGeometry.Smooth h := hsmImpl
  exact IsComponentCompatiblePullback.isComponentCompatiblePullbackBase hGeom T hT.valid Y q h hq hT'.valid

theorem hGeom_2 (hGeom : MonomialGeometryHypotheses.{u}) :
    MarkedIdealWithBoundaryScheme.{u} :=
  hTIsLocallyMonomialTriple (hGeomHT hGeom)

end MonomialCenter

end FunctorialResolution

end
