import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.PrincipalizationCertificateClosed
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace MonomialCenter

def IsMonomialNear {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure IsLocallyMonomialTriple (T : MarkedIdealWithBoundary.{u}) : Prop where
  valid : T.IsAdmissibleImpl
  monomialNear : ∀ x ∈ orderAtLeastLocus T.ideal T.mult, IsMonomialNear T.boundary T.ideal x

theorem IsLocallyMonomialTriple.isLocallyMonomialTriple {T : MarkedIdealWithBoundary.{u}}
    (h : MarkedIdealWithBoundaryValidIsData T) : IsLocallyMonomialTriple T :=
  ⟨h.valid, fun x _ => h.monomial x⟩

structure IsLocallyMonomialPrincipalization (P : ℕ → Prop) (F : PrincipalizationAssignment.{u}) : Prop where
  center_subset_boundaryLocus :
    ∀ (T : MarkedIdealWithBoundary.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length,
        (↑((F T).center i).support : Set ↥((F T).schemeAt i)) ⊆
          MarkedSequenceOfBlowups.boundaryLocus (F T) i
  cert :
    ∀ (T : MarkedIdealWithBoundary.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length,
        PrincipalizationCertificate ((F T).schemeAt i) (MarkedSequenceOfBlowups.projectionToSpec (F T) i) ((F T).ideal i) T.mult
          (MarkedSequenceOfBlowups.boundaryLocus (F T) i) ((F T).center i)
  base_change :
    ∀ (T : MarkedIdealWithBoundary.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.baseChangeImpl L f).scheme.IdealSheafData),
        MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl L f).boundary E' →
          IsLocallyMonomialTriple ((T.baseChangeImpl L f).withBoundary E') →
            P ((T.baseChangeImpl L f).withBoundary E').dim →
              IsPullbackBlowupSequence
                (Limits.pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
                (F ((T.baseChangeImpl L f).withBoundary E')).toSequenceOfBlowups (F T).toSequenceOfBlowups
  base_change_strict :
    ∀ (T : MarkedIdealWithBoundary.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.baseChangeImpl L f).scheme.IdealSheafData),
        MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl L f).boundary E' →
          IsLocallyMonomialTriple ((T.baseChangeImpl L f).withBoundary E') →
            P ((T.baseChangeImpl L f).withBoundary E').dim →
              IsStrictPullbackBlowupSeq
                (Limits.pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
                (F ((T.baseChangeImpl L f).withBoundary E')).toSequenceOfBlowups (F T).toSequenceOfBlowups
  center_eq :
    ∀ (T : MarkedIdealWithBoundary.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length,
        (F T).center i = monomialCenter ((F T).ideal i) T.mult ((F T).boundary i)
  minLevel_ne_zero :
    ∀ (T : MarkedIdealWithBoundary.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length, minIndexCard ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  key_le :
    ∀ (T : MarkedIdealWithBoundary.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ t, t + 1 < (F T).length →
        (centerInvariant ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (centerInvariant ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  monomial_near :
    ∀ (T : MarkedIdealWithBoundary.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i ≤ (F T).length, ∀ x ∈ orderAtLeastLocus ((F T).ideal i) T.mult,
        IsMonomialNear ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ (T : MarkedIdealWithBoundary.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length, (↑((F T).center i).support : Set ↥((F T).schemeAt i)).Nonempty
  resolvesImpl :
    ∀ (T : MarkedIdealWithBoundary.{u}), IsLocallyMonomialTriple T → P T.dim →
      MarkedSequenceOfBlowups.IsResolution (F T)
  smooth_pullback :
    ∀ (T : MarkedIdealWithBoundary.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.objSpec = q →
        ∀ (E' : List Y.IdealSheafData),
          MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
            IsLocallyMonomialTriple ((T.pullbackAlong Y q h).withBoundary E') →
              P ((T.pullbackAlong Y q h).withBoundary E').dim →
                IsPullbackBlowupSequence h
                  (F ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups (F T).toSequenceOfBlowups
  smooth_pullback_strict :
    ∀ (T : MarkedIdealWithBoundary.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.objSpec = q →
        ∀ (E' : List Y.IdealSheafData),
          MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
            IsLocallyMonomialTriple ((T.pullbackAlong Y q h).withBoundary E') →
              P ((T.pullbackAlong Y q h).withBoundary E').dim →
                IsStrictPullbackBlowupSeq h
                  (F ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups (F T).toSequenceOfBlowups
  trivial_of_coSupport_empty :
    ∀ (T : MarkedIdealWithBoundary.{u}), IsLocallyMonomialTriple T → P T.dim →
      orderAtLeastLocus T.ideal T.mult = ∅ → (F T).length = 0

def MarkedIdealWithBoundaryIsLocally : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}), IsLocallyMonomialTriple T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.objSpec = q →
      IsLocallyMonomialTriple (T.pullbackAlong Y q h) →
      ((minIndexCard (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (centerInvariant T.ideal T.mult T.boundary).Le
            (centerInvariant (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((centerInvariant T.ideal T.mult T.boundary).rank =
              (centerInvariant (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (centerInvariant T.ideal T.mult T.boundary).value =
              (centerInvariant (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (centerInvariant T.ideal T.mult T.boundary).sortedIndices =
              (centerInvariant (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).sortedIndices) →
          monomialCenter (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (monomialCenter T.ideal T.mult T.boundary).comap h) ∧
        ((monomialCenter T.ideal T.mult T.boundary).comap h = ⊤ →
          (centerInvariant T.ideal T.mult T.boundary).LtImpl
              (centerInvariant (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            minIndexCard (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

theorem hTIsLocallyMonomialTriple (H : MarkedIdealWithBoundaryIsLocally.{u}) : MarkedIdealWithBoundaryScheme.{u} := by
  intro T hT Y q h _ hq hT'
  exact H T (IsLocallyMonomialTriple.isLocallyMonomialTriple hT) Y q h hq
    (IsLocallyMonomialTriple.isLocallyMonomialTriple hT')

end MonomialCenter

end FunctorialResolution

end
