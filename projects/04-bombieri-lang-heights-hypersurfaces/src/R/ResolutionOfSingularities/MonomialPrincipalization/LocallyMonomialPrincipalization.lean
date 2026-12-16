import Mathlib
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.BlowupSequences.StrictPullbackCriterion
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.LocallyMonomial
import R.ResolutionOfSingularities.MonomialPrincipalization.ComapSubmodule
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialCasePrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalizationBaseChange
import R.ResolutionOfSingularities.MonomialPrincipalization.BoundaryRelabeling
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace FunctorialResolution

def OrderAtBaseFieldChangeInvariance : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.objSpec = pB →
      ∀ (IBImpl : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@MarkedIdealWithBoundary.mk T.base T.instField B pB IBImpl T.mult EB).IsAdmissibleImpl →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.objSpec (specMapOfFieldHom T.base L f)),
          IsPullback a b' b (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) →
          ∀ (A : B.IdealSheafData) (y : ↥Q), orderAt (A.comap a) y = orderAt A (a y)

instance instSurjectivePullbackFstSpecMapField (k L : Type u) [Field k] [Field L]
    (f : k →+* L) (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) :
    AlgebraicGeometry.Surjective (pullback.fst p (specMapOfFieldHom k L f)) :=
  inferInstance

private theorem isPullbackBlowupSequence_monomialPrincipalization_baseChange (hGeom : MonomialGeometryHypotheses.{u})
    (hinv : ComapIsoInvariance.{u})
    (hordImpl : OrderAtBaseFieldChangeInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (hT : MonomialCenter.IsLocallyMonomialTriple T) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) (E' : List (T.baseChangeImpl L f).scheme.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl L f).boundary E')
    (hT' : MonomialCenter.IsLocallyMonomialTriple ((T.baseChangeImpl L f).withBoundary E')) :
    IsPullbackBlowupSequence (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
      (monomialPrincipalization hinv ((T.baseChangeImpl L f).withBoundary E')).toSequenceOfBlowups
      (monomialPrincipalization hinv T).toSequenceOfBlowups := by
  have : AlgebraicGeometry.Flat (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) :=
    inferInstance
  have hValuationIdentityIdentity : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.objSpec = pB →
      ∀ (IBImpl : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@MarkedIdealWithBoundary.mk T.base T.instField B pB IBImpl T.mult EB).IsAdmissibleImpl →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.objSpec (specMapOfFieldHom T.base L f)),
          IsPullback a b' b (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) →
          ∀ (A : B.IdealSheafData) (z : ↥Q), orderAt (A.comap a) z = orderAt A (a z) :=
    hordImpl T hT.valid L f
  exact monomialPrincipalization_isPullbackBlowupSequence_of_flat hGeom hinv T
    (pullback T.objSpec (specMapOfFieldHom T.base L f)) L
    (pullback.snd T.objSpec (specMapOfFieldHom T.base L f))
    (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) E' hT hE.symm hT' hValuationIdentityIdentity

theorem isLocallyMonomialPrincipalization_monomialPrincipalization
    (hGeom : MonomialGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u})
    (hordImpl : OrderAtBaseFieldChangeInvariance.{u}) (P : ℕ → Prop) :
    MonomialCenter.IsLocallyMonomialPrincipalization P (monomialPrincipalization hinv) := by
  have hmonomial := isMonomialCasePrincipalization_monomialPrincipalization hGeom hinv
  have hNeInProof : ∀ T : MarkedIdealWithBoundary.{u}, MonomialCenter.IsLocallyMonomialTriple T →
      ∀ i : ℕ, i < (monomialPrincipalization hinv T).length →
        (monomialPrincipalization hinv T).center i ≠ ⊤ := fun T hT i hi =>
    (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
      (monomialPrincipalization_center_support_nonempty hGeom hinv T hT i hi)
  refine
    { center_subset_boundaryLocus := fun T hT _ => hmonomial.center_subset_boundaryLocus T hT
      cert := fun T hT _ => hmonomial.cert T hT
      base_change := ?_
      base_change_strict := ?_
      center_eq := fun T hT _ => hmonomial.center_eq T hT
      minLevel_ne_zero := fun T hT _ => hmonomial.minLevel_ne_zero T hT
      key_le := fun T hT _ => hmonomial.key_le T hT
      monomial_near := fun T hT _ => hmonomial.monomial_near T hT
      center_nonempty := fun T hT _ => hmonomial.center_nonempty T hT
      resolvesImpl := fun T hT _ => hmonomial.resolvesImpl T hT
      smooth_pullback := ?_
      smooth_pullback_strict := ?_
      trivial_of_coSupport_empty := fun T hT _ => hmonomial.trivial_of_coSupport_empty T hT }
  · intro T hT _ L instL instCZ f E' hE hT' _
    exact isPullbackBlowupSequence_monomialPrincipalization_baseChange hGeom hinv hordImpl T hT L f E' hE hT'
  · intro T hT _ L instL instCZ f E' hE hT' _
    exact (isPullbackBlowupSequence_monomialPrincipalization_baseChange hGeom hinv hordImpl T hT L f E' hE
      hT').isStrictPullback_of_surjective (hNeInProof T hT)
  · intro T hT _ Y q h hsmoothImpl hq E' hE hT' _
    exact monomialPrincipalization_isPullbackBlowupSequence_of_smooth hGeom hinv T hT Y q h hq E' hE hT'
  · intro T hT _ Y q h hsmoothImpl instSurj hq E' hE hT' _
    exact (monomialPrincipalization_isPullbackBlowupSequence_of_smooth hGeom hinv T hT Y q h hq E' hE
      hT').isStrictPullback_of_surjective (hNeInProof T hT)

end FunctorialResolution
