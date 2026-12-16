import Mathlib
import R.ResolutionOfSingularities.EtaleCoordinates.EtaleChartFieldBaseChange
import R.BlowupsOfSchemes.BlowupSequences.SupportFlatPullback
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace MarkedIdealWithBoundary

theorem isAdmissible_baseChange (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) : (T.baseChangeImpl L f).IsAdmissibleImpl := by
  have := hV.smooth
  have := hV.locallyOfFiniteType
  have := hV.quasiCompactImpl
  have hflatImpl : AlgebraicGeometry.Flat (specMapOfFieldHom T.base L f) :=
    instFlatSpecMapOfFieldHom T.base L f
  have hfst : AlgebraicGeometry.Flat (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) :=
    inferInstance
  refine
    { charZero := ‹CharZero L›
      locallyOfFiniteType := ?_
      nonzeroOnComponents := ?_
      one_le_mult := hV.one_le_mult
      quasiCompactImpl := ?_
      smooth := ?_
      sncImpl := ?_ }
  · exact
      (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd T.objSpec (specMapOfFieldHom T.base L f)))
  · exact hV.nonzeroOnComponents.comap_of_flat
      (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
  · exact
      (inferInstance : AlgebraicGeometry.QuasiCompact
        (pullback.snd T.objSpec (specMapOfFieldHom T.base L f)))
  · exact smooth_pullbackSnd_specMap T.objSpec (CommRingCat.ofHom f)
  · exact inStrictNormalCrossingPosition_comap_pullback_specMap T.objSpec (CommRingCat.ofHom f) T.boundary hV.sncImpl

end MarkedIdealWithBoundary

end FunctorialResolution
