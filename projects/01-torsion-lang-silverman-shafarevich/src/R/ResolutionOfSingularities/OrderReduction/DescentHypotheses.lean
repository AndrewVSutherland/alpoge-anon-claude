import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.PrincipalizationCertificateClosed
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.OrderReduction.StrictPullbackBlowupSeq
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace FunctorialResolution

namespace MaxContactFunctoriality

@[reducible] def lowerDimensionalFamily (A : ℕ → PrincipalizationAssignment.{u}) (T : MarkedIdealWithBoundary.{u}) :
    ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2 :=
  fun S _ j => A j S

noncomputable def maxContactPrincipalization (hinv : ComapIsoInvariance.{u}) (A : ℕ → PrincipalizationAssignment.{u}) :
    PrincipalizationAssignment.{u} :=
  fun T => MaxContactReduction.reduceOrder hinv T (lowerDimensionalFamily A T)

@[simp] theorem maxContactPrincipalization_apply (hinv : ComapIsoInvariance.{u}) (A : ℕ → PrincipalizationAssignment.{u})
    (T : MarkedIdealWithBoundary.{u}) :
    maxContactPrincipalization hinv A T = MaxContactReduction.reduceOrder hinv T (lowerDimensionalFamily A T) := rfl

structure OrderReductionHypotheses (P : ℕ → Prop) (T : MarkedIdealWithBoundary.{u}) : Prop where
  dim_prop : P T.dim
  orderLE : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)
  coSupport_nonempty : (orderAtLeastLocus T.ideal T.mult).Nonempty
  valid : T.IsAdmissibleImpl

theorem OrderReductionHypotheses.orderAtLeastLocus_ne_empty {P : ℕ → Prop} {T : MarkedIdealWithBoundary.{u}} (h : OrderReductionHypotheses P T) :
    orderAtLeastLocus T.ideal T.mult ≠ ∅ :=
  h.coSupport_nonempty.ne_empty

def IsLocalIsomorphism {W' W : Scheme.{u}} (g : W' ⟶ W) : Prop :=
  ∀ x : ↥W', ∃ U : W'.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ g)

noncomputable abbrev coverBlowupSequence (hinv : ComapIsoInvariance.{u}) (A : ℕ → PrincipalizationAssignment.{u})
    (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    MarkedBlowupSequenceData (MaxContactCoverData.coverTriple T hvImpl).objSpec
      (MaxContactCoverData.coverTriple T hvImpl).ideal (MaxContactCoverData.coverTriple T hvImpl).mult
      (MaxContactCoverData.coverTriple T hvImpl).boundary :=
  MaxContactCoverData.coverMarkedBlowupData T hvImpl hinv (lowerDimensionalFamily A T)

structure MaxContactCoverProperties (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → PrincipalizationAssignment.{u}) : Prop where
  center_ne_top : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T),
    ∀ i < (coverBlowupSequence hinv A T h.valid).length,
      (coverBlowupSequence hinv A T h.valid).center i ≠ ⊤
  cert : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T), T.mult = 1 →
    ∀ i < (coverBlowupSequence hinv A T h.valid).length,
      OrderCertificate ((coverBlowupSequence hinv A T h.valid).toMarkedSequenceOfBlowups.schemeAt i)
        ((coverBlowupSequence hinv A T h.valid).toMarkedSequenceOfBlowups.objSpec i ≫
          (MaxContactCoverData.coverTriple T h.valid).objSpec)
        ((coverBlowupSequence hinv A T h.valid).toMarkedSequenceOfBlowups.ideal i) 1
        ((coverBlowupSequence hinv A T h.valid).toMarkedSequenceOfBlowups.boundaryLocus i)
        ((coverBlowupSequence hinv A T h.valid).toMarkedSequenceOfBlowups.center i)
  descendsImpl : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T),
    ∃ d : BlowupSequenceData T.scheme,
      IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl T h.valid)
        (coverBlowupSequence hinv A T h.valid).toBlowupSequenceData.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux
  hypersurfaceImpl : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T), T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.objSpec = q →
      IsSmoothDivisor T.objSpec (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).IsAdmissibleImpl →
      T.ideal = imageIdealSheaf e J →
      IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl T h.valid)
        (coverBlowupSequence hinv A T h.valid).toBlowupSequenceData.toSequenceOfBlowupsAux
        (A 0 (T.withBoundary [Scheme.Hom.ker e])).toSequenceOfBlowups
  resolvesImpl : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T),
    orderAtLeastLocus ((coverBlowupSequence hinv A T h.valid).ideal (coverBlowupSequence hinv A T h.valid).length)
      (MaxContactCoverData.tunedMult T) = ∅

structure DescentHypotheses (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u}) : Prop where
  tuning : IsMarkedIffBalancedTunedSheaf.{u}
  cert_descend : ∀ (k : Type u) [Field k] (W' W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (g : W' ⟶ W),
      IsLocalIsomorphism g → AlgebraicGeometry.Surjective g →
    ∀ (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
      OrderCertificate W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g) →
      OrderCertificate W p N μ Mem Z
  base_change : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChangeImpl L f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl L f).boundary E' →
      ((T.baseChangeImpl L f).withBoundary E').IsAdmissibleImpl →
      P ((T.baseChangeImpl L f).withBoundary E').dim →
      (∀ x : ↥((T.baseChangeImpl L f).withBoundary E').scheme,
        orderAt ((T.baseChangeImpl L f).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      IsPullbackBlowupSequence (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
        (maxContactPrincipalization hinv A ((T.baseChangeImpl L f).withBoundary E')).toSequenceOfBlowups
        (maxContactPrincipalization hinv A T).toSequenceOfBlowups
  base_change_strict : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChangeImpl L f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl L f).boundary E' →
      ((T.baseChangeImpl L f).withBoundary E').IsAdmissibleImpl →
      P ((T.baseChangeImpl L f).withBoundary E').dim →
      (∀ x : ↥((T.baseChangeImpl L f).withBoundary E').scheme,
        orderAt ((T.baseChangeImpl L f).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      IsStrictPullbackBlowupSeq (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
        (maxContactPrincipalization hinv A ((T.baseChangeImpl L f).withBoundary E')).toSequenceOfBlowups
        (maxContactPrincipalization hinv A T).toSequenceOfBlowups
  comp_openImmersion : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T) (d : BlowupSequenceData T.scheme)
      (D : StrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl T h.valid)
        (coverBlowupSequence hinv A T h.valid).toMarkedSequenceOfBlowups.toSequenceOfBlowups d.toSequenceOfBlowupsAux)
      (i : ℕ) (hi : i ≤ (coverBlowupSequence hinv A T h.valid).length),
      IsLocalIsomorphism
        (D.comp i ((coverBlowupSequence hinv A T h.valid).le_toSequenceOfBlowups_length hi))
  locallyNoetherian : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T) (d : BlowupSequenceData T.scheme),
      IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl T h.valid)
        (coverBlowupSequence hinv A T h.valid).toBlowupSequenceData.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux →
      (∀ i ≤ d.length, IsLocallyNoetherian (d.obj i)) ∧
      (∀ i ≤ (coverBlowupSequence hinv A T h.valid).length,
        IsLocallyNoetherian ((coverBlowupSequence hinv A T h.valid).obj i))
  isMarked : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T) (d : BlowupSequenceData T.scheme),
      IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl T h.valid)
        (coverBlowupSequence hinv A T h.valid).toBlowupSequenceData.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux →
      d.IsMarked T.objSpec (MaxContactCoverData.schemeIdealSheafData T h.valid)
        (MaxContactCoverData.tunedMult T) T.boundary
  isMarked_of_trim : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
    ∀ (d : BlowupSequenceData T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ),
      d.IsMarked T.objSpec I m (MaxContactReduction.dropTrivialBoundary T).boundary →
      d.IsMarked T.objSpec I m T.boundary
  order_le : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (s : T.SequenceOfBlowups_2) (i : ℕ), i ≤ s.length →
      ∀ x : ↥(s.toSequenceOfBlowups.schemeAt i), orderAt (s.ideal i) x ≤ (T.mult : ℕ∞)
  smooth_pullback : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g], g ≫ T.objSpec = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q g).boundary E' →
      ((T.pullbackAlong Y q g).withBoundary E').IsAdmissibleImpl →
      P ((T.pullbackAlong Y q g).withBoundary E').dim →
      (∀ x : ↥((T.pullbackAlong Y q g).withBoundary E').scheme,
        orderAt ((T.pullbackAlong Y q g).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      IsPullbackBlowupSequence g
        (maxContactPrincipalization hinv A ((T.pullbackAlong Y q g).withBoundary E')).toSequenceOfBlowups
        (maxContactPrincipalization hinv A T).toSequenceOfBlowups
  smooth_pullback_strict : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Surjective g], g ≫ T.objSpec = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q g).boundary E' →
      ((T.pullbackAlong Y q g).withBoundary E').IsAdmissibleImpl →
      P ((T.pullbackAlong Y q g).withBoundary E').dim →
      (∀ x : ↥((T.pullbackAlong Y q g).withBoundary E').scheme,
        orderAt ((T.pullbackAlong Y q g).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      IsStrictPullbackBlowupSeq g
        (maxContactPrincipalization hinv A ((T.pullbackAlong Y q g).withBoundary E')).toSequenceOfBlowups
        (maxContactPrincipalization hinv A T).toSequenceOfBlowups
  flat_coverMap : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T),
      AlgebraicGeometry.Flat (MaxContactCoverData.coverMapImpl T h.valid)
  surjective_coverMap : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T),
      AlgebraicGeometry.Surjective (MaxContactCoverData.coverMapImpl T h.valid)
  valid_subst_ker : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.objSpec = q →
    ∀ J : Y.IdealSheafData, (T.subst Y q J ([] : List Y.IdealSheafData)).IsAdmissibleImpl →
    ∀ (ε : Y ⟶ (Scheme.Hom.ker e).subscheme),
      ε ≫ (Scheme.Hom.ker e).subschemeι = e →
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec) (imageIdealSheaf ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).IsAdmissibleImpl ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec) (imageIdealSheaf ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).dim =
        (T.subst Y q J ([] : List Y.IdealSheafData)).dim
  tunedIdeal_of_mult_one : ∀ (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl), T.mult = 1 →
      MaxContactCoverData.schemeIdealSheafData T hvImpl = T.ideal
  valid_trim : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → (MaxContactReduction.dropTrivialBoundary T).IsAdmissibleImpl
  valid_withDivisor : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → T.boundary = [] →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.objSpec = q →
      IsSmoothDivisor T.objSpec (Scheme.Hom.ker e) →
      (T.withBoundary [Scheme.Hom.ker e]).IsAdmissibleImpl

end MaxContactFunctoriality

end FunctorialResolution
