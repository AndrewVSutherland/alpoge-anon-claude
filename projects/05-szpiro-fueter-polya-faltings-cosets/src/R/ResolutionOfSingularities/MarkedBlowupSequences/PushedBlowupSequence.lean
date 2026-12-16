import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.EtaleCoordinates.SchemeMorphismProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.ComapSubschemeIso
import R.ResolutionOfSingularities.OrderReduction.OrderCertificateMonoOfSubset
import R.ResolutionOfSingularities.MonomialPrincipalization.PrincipalizationCertificateClosed
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorFamilyCenters
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientBlowupSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.LowerBoundaryData
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientEmbedding
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace DivisorReduction

abbrev pushedMarkedSeq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (restrictToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (ambientBlowupSeq hres hno T j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) s hpr).IsMarked
      T.objSpec T.ideal T.mult T.boundary) :
    T.SequenceOfBlowups_2 :=
  ((ambientBlowupSeq hres hno T j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) s hpr).toMarkedBlowupSequenceData
      T.objSpec T.ideal T.mult T.boundary hmkImpl).toMarkedSequenceOfBlowups

abbrev prependedPushedMarkedSeq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (containedComponentsIdeal T j hj))
    (s : (restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb
        (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr)).IsMarked
      T.objSpec T.ideal T.mult T.boundary) :
    T.SequenceOfBlowups_2 :=
  ((BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb
        (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr)).toMarkedBlowupSequenceData
      T.objSpec T.ideal T.mult T.boundary hmkImpl).toMarkedSequenceOfBlowups

end DivisorReduction

structure PushedBlowupSequenceProperties (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) : Prop where
  isOpen_preimage_preIdeal :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((DivisorReduction.containedComponentsIdeal T j hj).support : Set ↥T.scheme))
  algebraicGeometryEqBoundary_2 :
    ∀ (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
      (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
      (hmkImpl : (DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
          (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
            T.objSpec T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (DivisorReduction.embeddingIntoAmbient hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
            (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr 0) =
        (T.boundary.get ⟨j, hj⟩).comap
          (DivisorReduction.pushedMarkedSeq hres hno T j hj s hpr hmkImpl).isoZero.hom
  algebraicGeometryEqBoundary :
    ∀ (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
      (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
      (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
      (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
          (DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
            (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).IsMarked
            T.objSpec T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (DivisorReduction.embeddingIntoAmbient hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
            (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr 0) =
        ((T.boundary.get ⟨j, hj⟩).comap
            (DivisorReduction.prependedPushedMarkedSeq hres hno T j hj hb s hpr hmkImpl).isoZero.hom).comap
          ((DivisorReduction.prependedPushedMarkedSeq hres hno T j hj hb s hpr hmkImpl).transitionMapSucc 0)
  isSmoothDivisor_boundary_comap :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → ∀ (j : ℕ) (hj : j < T.boundary.length) (S : T.SequenceOfBlowups_2),
      IsSmoothDivisor (S.projectionToSpec 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
  markedSequenceOfBlowupsSubset :
    ∀ (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
      (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
      (hmkImpl : (DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
          (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
            T.objSpec T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.boundaryLocus t ⊆
          ⇑(DivisorReduction.embeddingIntoAmbient hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
              (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t) ⁻¹'
            ((DivisorReduction.pushedMarkedSeq hres hno T j hj s hpr hmkImpl).otherBoundaryLocus j t)
  markedSequenceOfBlowupsSubset_2 :
    ∀ (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
      (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
      (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
      (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
          (DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
            (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).IsMarked
            T.objSpec T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.boundaryLocus t ⊆
          ⇑(DivisorReduction.embeddingIntoAmbient hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
              (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t) ⁻¹'
            ((DivisorReduction.prependedPushedMarkedSeq hres hno T j hj hb s hpr hmkImpl).otherBoundaryLocus j (t + 1))
  one_le_mult : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → 1 ≤ T.mult
  isSmoothDivisor_ker_top :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), T.IsOrderBoundedByMult →
      T.IsBalancedImpl hV.locallyOfFiniteType →
      ∀ (j : ℕ) (hj : j < T.boundary.length), DivisorReduction.containedComponentsIdeal T j hj = ⊤ →
        (DivisorReduction.restrictToDivisor T j hj).IsAdmissibleImpl →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
          (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
          (hmkImpl : (DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
              (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
                T.objSpec T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          IsSmoothDivisor ((DivisorReduction.pushedMarkedSeq hres hno T j hj s hpr hmkImpl).projectionToSpec t)
            (AlgebraicGeometry.Scheme.Hom.ker
              (DivisorReduction.embeddingIntoAmbient hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
                (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t))
  isSmoothDivisor_ker_pre :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), T.IsOrderBoundedByMult →
      T.IsBalancedImpl hV.locallyOfFiniteType →
      ∀ (j : ℕ) (hj : j < T.boundary.length), DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤ →
        ∀ (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj)),
        (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissibleImpl →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
          (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
          (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
              (DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
                (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).IsMarked
                T.objSpec T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          IsSmoothDivisor ((DivisorReduction.prependedPushedMarkedSeq hres hno T j hj hb s hpr hmkImpl).projectionToSpec (t + 1))
            (AlgebraicGeometry.Scheme.Hom.ker
              (DivisorReduction.embeddingIntoAmbient hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
                (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t))
  markedSequenceOfBlowupsEqEmbedding_2 :
    ∀ (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
      (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
      (hmkImpl : (DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
          (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
            T.objSpec T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.projectionToSpec t =
          DivisorReduction.embeddingIntoAmbient hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
              (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t ≫
            (DivisorReduction.pushedMarkedSeq hres hno T j hj s hpr hmkImpl).projectionToSpec t
  markedSequenceOfBlowupsEqEmbedding :
    ∀ (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
      (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
      (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
      (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
          (DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
            (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).IsMarked
            T.objSpec T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.projectionToSpec t =
          DivisorReduction.embeddingIntoAmbient hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
              (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t ≫
            (DivisorReduction.prependedPushedMarkedSeq hres hno T j hj hb s hpr hmkImpl).projectionToSpec (t + 1)
  support_imageIdeal_subset_ker :
    ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
      (I : X.IdealSheafData),
      ((imageIdealSheaf f I).support : Set ↥Y) ⊆
        ((AlgebraicGeometry.Scheme.Hom.ker f).support : Set ↥Y)
  support_preIdeal_subset_boundary :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ((DivisorReduction.containedComponentsIdeal T j hj).support : Set ↥T.scheme) ⊆
        ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme)

private def HasSmoothDivisorTransforms (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (S : T.SequenceOfBlowups_2) : Prop :=
  ∃ (D : (t : ℕ) → (S.schemeAt t).IdealSheafData) (b : Bool),
    (∀ t ≤ S.length, IsSmoothDivisor (S.projectionToSpec t) (D t)) ∧
    D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom ∧
    (∀ t < S.length,
        ((S.center t).support : Set ↥(S.schemeAt t)) ⊆ ((D t).support : Set ↥(S.schemeAt t))) ∧
    (b = true →
      0 < S.length ∧
      IsOpen (⇑(D 0).subschemeι ⁻¹' (((S.center 0).support : Set ↥(S.schemeAt 0)))) ∧
      D 1 = (D 0).comap (S.transitionMapSucc 0)) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
        D (t + 1) = strictTransform (S.transitionMapSucc t) (S.center t) (D t)) ∧
    (orderAtLeastLocus S.lastIdeal T.mult ∩ ((D S.length).support : Set ↥(S.schemeAt S.length)) = ∅) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
      ∃ J : (D t).subscheme.IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.otherBoundaryLocus j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        PrincipalizationCertificate (D t).subscheme ((D t).subschemeι ≫ S.projectionToSpec t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.otherBoundaryLocus j t)
          ((S.center t).comap (D t).subschemeι))

private theorem divisorReductionShape_of_strictTransforms {T : MarkedIdealWithBoundary.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.SequenceOfBlowups_2) (len : ℕ) (D : (t : ℕ) → (S.schemeAt t).IdealSheafData) (hlen : S.length = len)
    (h1 : ∀ t ≤ len, IsSmoothDivisor (S.projectionToSpec t) (D t))
    (h2 : D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3 : ∀ t < len, ((S.center t).support : Set ↥(S.schemeAt t)) ⊆ ((D t).support : Set ↥(S.schemeAt t)))
    (h5 : ∀ t < len, D (t + 1) = strictTransform (S.transitionMapSucc t) (S.center t) (D t))
    (h6Impl : orderAtLeastLocus (S.ideal len) T.mult ∩ ((D len).support : Set ↥(S.schemeAt len)) = ∅)
    (h7 : ∀ t < len, ∃ J : (D t).subscheme.IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.otherBoundaryLocus j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        PrincipalizationCertificate (D t).subscheme ((D t).subschemeι ≫ S.projectionToSpec t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.otherBoundaryLocus j t)
          ((S.center t).comap (D t).subschemeι)) :
    HasSmoothDivisorTransforms T j hj S := by
  subst hlen
  refine ⟨D, false, h1, h2, h3, fun hbbImpl => Bool.noConfusion hbbImpl, fun t ht _ => h5 t ht, ?_,
    fun t ht _ => h7 t ht⟩
  rw [MarkedSequenceOfBlowups.lastIdeal_eq]
  exact h6Impl

private theorem divisorReductionShape_of_pullback_then_strictTransforms {T : MarkedIdealWithBoundary.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.SequenceOfBlowups_2) (len : ℕ) (hlen : S.length = len + 1)
    (D0Impl : (S.schemeAt 0).IdealSheafData) (Dd : (t : ℕ) → (S.schemeAt (t + 1)).IdealSheafData)
    (h1a : IsSmoothDivisor (S.projectionToSpec 0) D0Impl)
    (h1b : ∀ t ≤ len, IsSmoothDivisor (S.projectionToSpec (t + 1)) (Dd t))
    (h2 : D0Impl = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3a : ((S.center 0).support : Set ↥(S.schemeAt 0)) ⊆ (D0Impl.support : Set ↥(S.schemeAt 0)))
    (h3bImpl : ∀ t < len, ((S.center (t + 1)).support : Set ↥(S.schemeAt (t + 1))) ⊆
        ((Dd t).support : Set ↥(S.schemeAt (t + 1))))
    (h4 : IsOpen (⇑D0Impl.subschemeι ⁻¹' ((S.center 0).support : Set ↥(S.schemeAt 0))))
    (h4Impl : Dd 0 = D0Impl.comap (S.transitionMapSucc 0))
    (h5 : ∀ t < len, Dd (t + 1) =
        strictTransform (S.transitionMapSucc (t + 1)) (S.center (t + 1)) (Dd t))
    (h6Impl : orderAtLeastLocus (S.ideal (len + 1)) T.mult ∩
             ((Dd len).support : Set ↥(S.schemeAt (len + 1))) = ∅)
    (h7 : ∀ t < len, ∃ J : (Dd t).subscheme.IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥(Dd t).subscheme,
            (Dd t).subschemeι x ∉ S.otherBoundaryLocus j (t + 1) →
              ∃ V : (Dd t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal (t + 1)).comap (Dd t).subschemeι).comap V.ι) ∧
        PrincipalizationCertificate (Dd t).subscheme ((Dd t).subschemeι ≫ S.projectionToSpec (t + 1)) J T.mult
          (⇑(Dd t).subschemeι ⁻¹' S.otherBoundaryLocus j (t + 1))
          ((S.center (t + 1)).comap (Dd t).subschemeι)) :
    HasSmoothDivisorTransforms T j hj S := by
  refine ⟨fun t => Nat.rec (motive := fun t => (S.schemeAt t).IdealSheafData) D0Impl
      (fun t' _ => Dd t') t, true, ?_, h2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | t) ht
    · exact h1a
    · rw [hlen] at ht
      exact h1b t (by omega)
  · rintro (_ | t) ht
    · exact h3a
    · rw [hlen] at ht
      exact h3bImpl t (by omega)
  · intro _
    refine ⟨?_, h4, h4Impl⟩
    rw [hlen]
    exact Nat.succ_pos len
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h5 t (by omega)
  · rw [MarkedSequenceOfBlowups.lastIdeal_eq, hlen]
    exact h6Impl
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h7 t (by omega)

private theorem imageIdealSheafEqJ {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] (I : X.IdealSheafData) :
    (imageIdealSheaf f I).comap f = I :=
  comap_map_of_isClosedImmersion f I

private theorem orderAtLeastLocus_comap_iso_eq_empty {X Y : Scheme.{u}} (e : X ≅ Y)
    (I : Y.IdealSheafData) (m : ℕ) (h : orderAtLeastLocus I m = (∅ : Set ↥Y)) :
    orderAtLeastLocus (I.comap e.hom) m = (∅ : Set ↥X) := by
  rw [orderAtLeastLocus_comap_iso_hom_eq_preimage, h, Set.preimage_empty]

private theorem exists_principalizationCertificate_ker_of_isClosedImmersion {k : Type u} [Field k]
    {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
    (pXImpl : X ⟶ Spec (CommRingCat.of k)) (pYImpl : Y ⟶ Spec (CommRingCat.of k))
    (I Z : X.IdealSheafData) (m : ℕ) (Mem : Set ↥X) (MemY : Set ↥Y)
    (IYImpl ZY : Y.IdealSheafData)
    (hp : pXImpl = f ≫ pYImpl)
    (hMem : Mem ⊆ ⇑f ⁻¹' MemY)
    (hIY : IYImpl.comap f = I)
    (hZY : ZY = imageIdealSheaf f Z)
    (hnz : NonzeroOnComponents I)
    (hcert : PrincipalizationCertificate X pXImpl I m Mem Z) :
    ∃ J : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.IdealSheafData,
      NonzeroOnComponents J ∧
      (∀ x : ↥(AlgebraicGeometry.Scheme.Hom.ker f).subscheme,
          (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x ∉ MemY →
            ∃ V : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens, x ∈ V ∧
              J.comap V.ι =
                (IYImpl.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι).comap V.ι) ∧
      PrincipalizationCertificate (AlgebraicGeometry.Scheme.Hom.ker f).subscheme
        ((AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ pYImpl) J m
        (⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' MemY)
        (ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι) := by
  have hpe : (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ pYImpl =
      (kerSubschemeIso f).hom ≫ pXImpl := by
    rw [hp, ← Category.assoc, kerSubschemeIso_hom_comp]
  have hidImpl : I.comap (kerSubschemeIso f).hom =
      IYImpl.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι := by
    rw [← hIY, ← kerSubschemeIso_hom_comp f, Scheme.IdealSheafData.comap_comp]
  refine ⟨I.comap (kerSubschemeIso f).hom,
    nonzeroOnComponents_comap_iso_hom (kerSubschemeIso f) I hnz, ?_, ?_⟩
  · intro x _
    refine ⟨⊤, trivial, ?_⟩
    exact congrArg
      (fun J => J.comap (⊤ : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens).ι) hidImpl
  · have hcert1 := PrincipalizationCertificate.comap_iso_of_eq_iso_hom_comp (kerSubschemeIso f) hpe hcert
    have hsub : ⇑(kerSubschemeIso f).hom ⁻¹' Mem ⊆
        ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' MemY := by
      intro x hx
      rw [Set.mem_preimage] at hx
      have h2 := hMem hx
      rw [Set.mem_preimage] at h2
      have hb0Impl : ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x
          = ⇑f (⇑(kerSubschemeIso f).hom x) := by
        rw [← kerSubschemeIso_hom_comp f]
        simp
      rw [Set.mem_preimage, hb0Impl]
      exact h2
    have hZe : ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι
        = Z.comap (kerSubschemeIso f).hom := by
      rw [hZY, ← kerSubschemeIso_hom_comp f, Scheme.IdealSheafData.comap_comp,
        imageIdealSheafEqJ f Z]
    rw [hZe]
    exact principalizationCertificate_mono_of_subset hsub hcert1

private theorem divisorReductionShape_of_orderAtLeastLocus_empty {T : MarkedIdealWithBoundary.{u}} (j : ℕ)
    (hj : j < T.boundary.length) (S : T.SequenceOfBlowups_2) (hlen : S.length = 0)
    (hsmImpl : IsSmoothDivisor (S.projectionToSpec 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom))
    (hcs : orderAtLeastLocus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    HasSmoothDivisorTransforms T j hj S := by
  refine divisorReductionShape_of_strictTransforms j hj S 0
    (fun t => Nat.rec (motive := fun t => (S.schemeAt t).IdealSheafData)
      ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom) (fun _ _ => ⊤) t) hlen ?_ rfl ?_ ?_ ?_ ?_
  · intro t ht
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    exact hsmImpl
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · have hz : orderAtLeastLocus (S.ideal 0) T.mult = (∅ : Set ↥(S.schemeAt 0)) := by
      rw [MarkedSequenceOfBlowups.ideal_zero]
      exact orderAtLeastLocus_comap_iso_eq_empty S.isoZero T.ideal T.mult hcs
    rw [hz, Set.empty_inter]
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)

private theorem schemeEqStrictTransform_2 (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData)
    (s : (DivisorReduction.restrictToBoundaryDivisor T j hj I₀ E₀).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Scheme.Hom.ker
        (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj I₀ E₀ s hpr
          (t + 1)) =
      strictTransform
        ((DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj I₀ E₀ s hpr).map t)
        ((DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj I₀ E₀ s hpr).center t)
        (AlgebraicGeometry.Scheme.Hom.ker
          (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj I₀ E₀ s hpr
            t)) := by
  have hlt : t < (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.length := by
    rw [show (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.length = s.length from
      MarkedBlowupSequenceData.ofMarkedSequence_length s]
    exact ht
  exact ker_embeddingIntoAmbientBlowupSequence_succ (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres blowupPreservesNoetherian hpr t hlt

private def divisorIdealWithoutBlowup (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.objSpec T.ideal T.mult T.boundary) (t : ℕ) :
    ((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmkImpl).schemeAt
      t).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t)

private theorem length_ambientMarkedSeq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.objSpec T.ideal T.mult T.boundary) :
    (DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmkImpl).length =
      s.length :=
  DivisorReduction.ambientBlowupSeq_length hres blowupPreservesNoetherian T j hj
    (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr

private theorem isSmoothDivisor_ambientMarkedSeq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshapeImpl : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissibleImpl)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalancedImpl hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : DivisorReduction.containedComponentsIdeal T j hj = ⊤)
    (hvl : (DivisorReduction.restrictToDivisor T j hj).IsAdmissibleImpl)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.objSpec T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      IsSmoothDivisor
        ((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmkImpl).projectionToSpec t)
        (divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl t) :=
  hshapeImpl.isSmoothDivisor_ker_top T hV hO hD j hj htop hvl s hpr hmkImpl

private theorem divisorTransform_zero_eq_comap_isoObjZero (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshapeImpl : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.objSpec T.ideal T.mult T.boundary) :
    divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl 0 =
      (T.boundary.get ⟨j, hj⟩).comap
        (DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
          hmkImpl).isoZero.hom :=
  hshapeImpl.algebraicGeometryEqBoundary_2 T j hj s hpr hmkImpl

private theorem center_ambientMarkedSeq_eq_imageIdealSheaf (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.objSpec T.ideal T.mult T.boundary) (t : ℕ) :
    (DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmkImpl).center t =
      imageIdealSheaf (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t)
        (s.center t) :=
  DivisorReduction.ambientBlowupSeq_center_eq_imageIdealSheaf hres blowupPreservesNoetherian
    T j hj (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t

private theorem support_center_ambientBlowupSeq_subset (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshapeImpl : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.objSpec T.ideal T.mult T.boundary) (t : ℕ) :
    (((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
          hmkImpl).center t).support :
        Set ↥((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
          hmkImpl).schemeAt t)) ⊆
      ((divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl t).support :
        Set ↥((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
          hmkImpl).schemeAt t)) := by
  have := DivisorReduction.isClosedImmersion_embeddingIntoAmbient hres
    blowupPreservesNoetherian T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
    (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t
  rw [center_ambientMarkedSeq_eq_imageIdealSheaf hres T j hj s hpr hmkImpl t]
  exact hshapeImpl.support_imageIdeal_subset_ker _ _
    (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t) (s.center t)

private theorem divisorTransform_succ_eq_strictTransform (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.objSpec T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl (t + 1) =
        strictTransform
          (((DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s
                hpr).toMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary
              hmkImpl).toMarkedSequenceOfBlowups.transitionMapSucc t)
          (((DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s
                hpr).toMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary
              hmkImpl).toMarkedSequenceOfBlowups.center t)
          (divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl t) := by
  intro t ht
  rw [MarkedBlowupSequenceData.toMarkedSequence_blowupMorphism, MarkedBlowupSequenceData.toMarkedSequence_center]
  exact schemeEqStrictTransform_2 hres T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
    (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t ht

private theorem orderAtLeastLocus_inter_divisorTransform_eq_empty
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissibleImpl)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalancedImpl hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : DivisorReduction.containedComponentsIdeal T j hj = ⊤)
    (hvl : (DivisorReduction.restrictToDivisor T j hj).IsAdmissibleImpl)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.objSpec T.ideal T.mult T.boundary)
    (hfin : orderAtLeastLocus (s.ideal s.length) T.mult = ∅) :
    orderAtLeastLocus
        ((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmkImpl).ideal
          s.length) T.mult ∩
      ((divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl s.length).support :
        Set ↥((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
          hmkImpl).schemeAt s.length)) = ∅ :=
  hfacts.coSupport_inter_ker_eq_empty_top T hV hO hD j hj htop hvl s hpr hfin

private theorem exists_nonzeroOnComponents_certificate_ambientMarkedSeq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hshapeImpl : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissibleImpl)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalancedImpl hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : DivisorReduction.containedComponentsIdeal T j hj = ⊤)
    (hvl : (DivisorReduction.restrictToDivisor T j hj).IsAdmissibleImpl)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.objSpec T.ideal T.mult T.boundary)
    (hcert : ∀ t < s.length,
      PrincipalizationCertificate (s.schemeAt t) (s.projectionToSpec t) (s.ideal t) T.mult (s.boundaryLocus t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl t).subscheme.IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥(divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl t).subscheme,
            (divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl t).subschemeι x ∉
                (DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
                  hmkImpl).otherBoundaryLocus j t →
              ∃ V : (divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
                      hmkImpl).ideal t).comap
                    (divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl t).subschemeι).comap V.ι) ∧
        PrincipalizationCertificate (divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl t).subscheme
          ((divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl t).subschemeι ≫
            (DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
              hmkImpl).projectionToSpec t) J T.mult
          (⇑(divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl t).subschemeι ⁻¹'
            (DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
              hmkImpl).otherBoundaryLocus j t)
          (((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
            hmkImpl).center t).comap (divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl t).subschemeι) := by
  intro t ht
  have := DivisorReduction.isClosedImmersion_embeddingIntoAmbient hres
    blowupPreservesNoetherian T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
    (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t
  exact exists_principalizationCertificate_ker_of_isClosedImmersion
    (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t)
    (s.projectionToSpec t)
    ((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmkImpl).projectionToSpec t)
    (s.ideal t) (s.center t) T.mult (s.boundaryLocus t)
    ((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
      hmkImpl).otherBoundaryLocus j t)
    ((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmkImpl).ideal t)
    ((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmkImpl).center t)
    (hshapeImpl.markedSequenceOfBlowupsEqEmbedding_2 T j hj s hpr hmkImpl t)
    (hshapeImpl.markedSequenceOfBlowupsSubset T j hj s hpr hmkImpl t ht)
    (hfacts.comap_ctrlIdeal_top T hV hO hD j hj htop hvl s hpr t (le_of_lt ht))
    (center_ambientMarkedSeq_eq_imageIdealSheaf hres T j hj s hpr hmkImpl t)
    (MarkedSequenceOfBlowups.nonzeroOnComponentsIdeal effectiveCartierSupportContainsNoComponent hvl s t (le_of_lt ht))
    (hcert t ht)

private theorem divisorReductionShape_ambientBlowupSeq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hshapeImpl : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissibleImpl)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalancedImpl hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : DivisorReduction.containedComponentsIdeal T j hj = ⊤)
    (hvl : (DivisorReduction.restrictToDivisor T j hj).IsAdmissibleImpl)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.objSpec T.ideal T.mult T.boundary)
    (hcert : ∀ t < s.length,
      PrincipalizationCertificate (s.schemeAt t) (s.projectionToSpec t) (s.ideal t) T.mult (s.boundaryLocus t) (s.center t))
    (hfin : orderAtLeastLocus (s.ideal s.length) T.mult = ∅) :
    HasSmoothDivisorTransforms T j hj
      (DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmkImpl) :=
  divisorReductionShape_of_strictTransforms j hj _ s.length (divisorIdealWithoutBlowup hres T j hj s hpr hmkImpl)
    (length_ambientMarkedSeq hres T j hj s hpr hmkImpl)
    (isSmoothDivisor_ambientMarkedSeq hres hshapeImpl T hV hO hD j hj htop hvl s hpr hmkImpl)
    (divisorTransform_zero_eq_comap_isoObjZero hres hshapeImpl T j hj s hpr hmkImpl)
    (fun t _ => support_center_ambientBlowupSeq_subset hres hshapeImpl T j hj s hpr hmkImpl t)
    (divisorTransform_succ_eq_strictTransform hres T j hj s hpr hmkImpl)
    (orderAtLeastLocus_inter_divisorTransform_eq_empty hres hfacts T hV hO hD j hj htop hvl s hpr hmkImpl hfin)
    (exists_nonzeroOnComponents_certificate_ambientMarkedSeq hres hfacts hshapeImpl T hV hO hD j hj htop hvl s hpr hmkImpl hcert)

private def divisorIdealAfterBlowup (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) (t : ℕ) :
    ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr hmkImpl).schemeAt
      (t + 1)).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t)

private theorem length_prependedAmbientSeq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) :
    (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr hmkImpl).length =
      s.length + 1 :=
  congrArg (fun m => m + 1)
    (DivisorReduction.ambientBlowupSeq_length hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)

private theorem isoObjZero_prependedAmbientSeq_eq_refl (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) :
    (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr hmkImpl).isoZero =
      Iso.refl T.scheme :=
  BlowupSequenceData.prepend_isoObjZero (DivisorReduction.containedComponentsIdeal T j hj) hb
    (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)

private theorem center_prependedAmbientSeq_zero (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) :
    (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr hmkImpl).center 0 =
      DivisorReduction.containedComponentsIdeal T j hj :=
  BlowupSequenceData.prepend_center_zero (DivisorReduction.containedComponentsIdeal T j hj) hb
    (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)

private theorem comap_boundary_isoObjZero_prependedAmbientSeq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) :
    (T.boundary.get ⟨j, hj⟩).comap
        (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmkImpl).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
  (congrArg (fun e => (T.boundary.get ⟨j, hj⟩).comap (Iso.hom e))
      (isoObjZero_prependedAmbientSeq_eq_refl hres T j hj hb s hpr hmkImpl)).trans
    (Scheme.IdealSheafData.comap_id _)

private theorem support_center_zero_prependedAmbientBlowupSeq_subset (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshapeImpl : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissibleImpl)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) :
    (((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmkImpl).center 0).support :
        Set ↥((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmkImpl).schemeAt 0)) ⊆
      ((((T.boundary.get ⟨j, hj⟩).comap
          (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
            hmkImpl).isoZero.hom).support) :
        Set ↥((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmkImpl).schemeAt 0)) := by
  rw [center_prependedAmbientSeq_zero hres T j hj hb s hpr hmkImpl,
    comap_boundary_isoObjZero_prependedAmbientSeq hres T j hj hb s hpr hmkImpl]
  exact hshapeImpl.support_preIdeal_subset_boundary T hV j hj

private theorem isOpen_preimage_support_center_zero_prependedAmbientSeq
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshapeImpl : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissibleImpl)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) :
    IsOpen (⇑((T.boundary.get ⟨j, hj⟩).comap
        (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmkImpl).isoZero.hom).subschemeι ⁻¹'
      ((((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmkImpl).center 0).support) :
        Set ↥((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmkImpl).schemeAt 0))) := by
  rw [center_prependedAmbientSeq_zero hres T j hj hb s hpr hmkImpl,
    comap_boundary_isoObjZero_prependedAmbientSeq hres T j hj hb s hpr hmkImpl]
  exact hshapeImpl.isOpen_preimage_preIdeal T hV j hj

private theorem center_prependedAmbientSeq_succ_eq_imageIdealSheaf (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) (t : ℕ) :
    (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
        hmkImpl).center (t + 1) =
      imageIdealSheaf (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t)
        (s.center t) :=
  DivisorReduction.ambientBlowupSeq_center_eq_imageIdealSheaf hres blowupPreservesNoetherian
    T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t

private theorem support_center_succ_prependedAmbientBlowupSeq_subset (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshapeImpl : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) (t : ℕ) :
    (((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmkImpl).center (t + 1)).support :
        Set ↥((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmkImpl).schemeAt (t + 1))) ⊆
      ((divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl t).support :
        Set ↥((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmkImpl).schemeAt (t + 1))) := by
  have := DivisorReduction.isClosedImmersion_embeddingIntoAmbient hres
    blowupPreservesNoetherian T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
    (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t
  rw [center_prependedAmbientSeq_succ_eq_imageIdealSheaf hres T j hj hb s hpr hmkImpl t]
  exact hshapeImpl.support_imageIdeal_subset_ker _ _
    (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t)
    (s.center t)

private theorem ker_embeddingIntoAmbient_succ_eq_strictTransform_prepend (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent) :
    ∀ t < s.length,
      AlgebraicGeometry.Scheme.Hom.ker
          (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
            (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr
            (t + 1)) =
        strictTransform
          ((BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
              (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                (DivisorReduction.lowerIdealAfterBlowup T j hj)
                (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).map (t + 1))
          ((BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
              (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                (DivisorReduction.lowerIdealAfterBlowup T j hj)
                (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).center (t + 1))
          (AlgebraicGeometry.Scheme.Hom.ker
            (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
              (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr
              t)) := by
  intro t ht
  rw [BlowupSequenceData.prepend_blowupMorphism_succ, BlowupSequenceData.prepend_center_succ]
  exact schemeEqStrictTransform_2 hres T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
    (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t ht

private theorem prependedDivisorTransform_succ_eq_strictTransform (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl (t + 1) =
        strictTransform
          (((BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
                (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                  (DivisorReduction.lowerIdealAfterBlowup T j hj)
                  (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).toMarkedBlowupSequenceData
              T.objSpec T.ideal T.mult T.boundary hmkImpl).toMarkedSequenceOfBlowups.transitionMapSucc (t + 1))
          (((BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
                (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                  (DivisorReduction.lowerIdealAfterBlowup T j hj)
                  (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).toMarkedBlowupSequenceData
              T.objSpec T.ideal T.mult T.boundary hmkImpl).toMarkedSequenceOfBlowups.center (t + 1))
          (divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl t) := by
  intro t ht
  rw [MarkedBlowupSequenceData.toMarkedSequence_blowupMorphism, MarkedBlowupSequenceData.toMarkedSequence_center]
  exact ker_embeddingIntoAmbient_succ_eq_strictTransform_prepend hres T j hj hb s hpr t ht

private theorem isSmoothDivisor_prependedAmbientSeq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshapeImpl : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissibleImpl)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalancedImpl hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hNeInProof : DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (hvl : (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissibleImpl)
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      IsSmoothDivisor
        ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmkImpl).projectionToSpec (t + 1))
        (divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl t) :=
  hshapeImpl.isSmoothDivisor_ker_pre T hV hO hD j hj hNeInProof hb hvl s hpr hmkImpl

private theorem prependedDivisorTransform_zero_eq_comap_blowupMorphism (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshapeImpl : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) :
    divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl 0 =
      ((T.boundary.get ⟨j, hj⟩).comap
          (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
            hmkImpl).isoZero.hom).comap
        ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmkImpl).transitionMapSucc 0) :=
  hshapeImpl.algebraicGeometryEqBoundary T j hj hb s hpr hmkImpl

private theorem orderAtLeastLocus_inter_prependedDivisorTransform_eq_empty
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissibleImpl)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalancedImpl hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hNeInProof : DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (hvl : (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissibleImpl)
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary)
    (hfin : orderAtLeastLocus (s.ideal s.length) T.mult = ∅) :
    orderAtLeastLocus
        ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmkImpl).ideal (s.length + 1)) T.mult ∩
      ((divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl s.length).support :
        Set ↥((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmkImpl).schemeAt (s.length + 1))) = ∅ :=
  hfacts.coSupport_inter_ker_eq_empty_pre T hV hO hD j hj hNeInProof hb hvl s hpr hfin

private theorem exists_nonzeroOnComponents_certificate_prependedAmbientSeq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hshapeImpl : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissibleImpl)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalancedImpl hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hNeInProof : DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (hvl : (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissibleImpl)
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary)
    (hcert : ∀ t < s.length,
      PrincipalizationCertificate (s.schemeAt t) (s.projectionToSpec t) (s.ideal t) T.mult (s.boundaryLocus t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl t).subscheme.IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥(divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl t).subscheme,
            (divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl t).subschemeι x ∉
                (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
                  hmkImpl).otherBoundaryLocus j (t + 1) →
              ∃ V : (divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
                      hmkImpl).ideal (t + 1)).comap
                    (divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl t).subschemeι).comap V.ι) ∧
        PrincipalizationCertificate (divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl t).subscheme
          ((divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl t).subschemeι ≫
            (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
              hmkImpl).projectionToSpec (t + 1)) J T.mult
          (⇑(divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl t).subschemeι ⁻¹'
            (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
              hmkImpl).otherBoundaryLocus j (t + 1))
          (((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
            hmkImpl).center (t + 1)).comap
              (divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl t).subschemeι) := by
  intro t ht
  have := DivisorReduction.isClosedImmersion_embeddingIntoAmbient hres
    blowupPreservesNoetherian T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
    (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t
  exact exists_principalizationCertificate_ker_of_isClosedImmersion
    (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t)
    (s.projectionToSpec t)
    ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
      hmkImpl).projectionToSpec (t + 1))
    (s.ideal t) (s.center t) T.mult (s.boundaryLocus t)
    ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
      hmkImpl).otherBoundaryLocus j (t + 1))
    ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
      hmkImpl).ideal (t + 1))
    ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
      hmkImpl).center (t + 1))
    (hshapeImpl.markedSequenceOfBlowupsEqEmbedding T j hj hb s hpr hmkImpl t)
    (hshapeImpl.markedSequenceOfBlowupsSubset_2 T j hj hb s hpr hmkImpl t ht)
    (hfacts.comap_ctrlIdeal_pre T hV hO hD j hj hNeInProof hb hvl s hpr t (le_of_lt ht))
    (center_prependedAmbientSeq_succ_eq_imageIdealSheaf hres T j hj hb s hpr hmkImpl t)
    (MarkedSequenceOfBlowups.nonzeroOnComponentsIdeal effectiveCartierSupportContainsNoComponent hvl s t (le_of_lt ht))
    (hcert t ht)

private theorem divisorReductionShape_prependedAmbientBlowupSeq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hshapeImpl : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissibleImpl)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalancedImpl hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hNeInProof : DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (hvl : (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissibleImpl)
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary)
    (hcert : ∀ t < s.length,
      PrincipalizationCertificate (s.schemeAt t) (s.projectionToSpec t) (s.ideal t) T.mult (s.boundaryLocus t) (s.center t))
    (hfin : orderAtLeastLocus (s.ideal s.length) T.mult = ∅) :
    HasSmoothDivisorTransforms T j hj
      (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr hmkImpl) :=
  divisorReductionShape_of_pullback_then_strictTransforms j hj _ s.length (length_prependedAmbientSeq hres T j hj hb s hpr hmkImpl)
    ((T.boundary.get ⟨j, hj⟩).comap
      (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr hmkImpl).isoZero.hom)
    (divisorIdealAfterBlowup hres T j hj hb s hpr hmkImpl)
    (hshapeImpl.isSmoothDivisor_boundary_comap T hV j hj
      (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr hmkImpl))
    (isSmoothDivisor_prependedAmbientSeq hres hshapeImpl T hV hO hD j hj hNeInProof hb hvl s hpr hmkImpl)
    rfl
    (support_center_zero_prependedAmbientBlowupSeq_subset hres hshapeImpl T hV j hj hb s hpr hmkImpl)
    (fun t _ => support_center_succ_prependedAmbientBlowupSeq_subset hres hshapeImpl T j hj hb s hpr hmkImpl t)
    (isOpen_preimage_support_center_zero_prependedAmbientSeq hres hshapeImpl T hV j hj hb s hpr hmkImpl)
    (prependedDivisorTransform_zero_eq_comap_blowupMorphism hres hshapeImpl T j hj hb s hpr hmkImpl)
    (prependedDivisorTransform_succ_eq_strictTransform hres T j hj hb s hpr hmkImpl)
    (orderAtLeastLocus_inter_prependedDivisorTransform_eq_empty hres hfacts T hV hO hD j hj hNeInProof hb hvl s hpr hmkImpl hfin)
    (exists_nonzeroOnComponents_certificate_prependedAmbientSeq hres hfacts hshapeImpl T hV hO hD j hj hNeInProof hb hvl s hpr hmkImpl hcert)

theorem exists_smoothDivisorSeq_divisorFamily_canonicalAlgorithmRules
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hshapeImpl : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (n : ℕ) (L O : PrincipalizationAssignment.{u})
    (hL : IsMaxOrderReduction (fun d => d < n) L O) (j : ℕ) :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), T.dim ≤ n → T.IsOrderBoundedByMult →
      T.IsBalancedImpl hV.locallyOfFiniteType → ∀ hj : j < T.boundary.length,
        ∃ (D : (t : ℕ) → (((canonicalAlgorithmRules hres).divisorFamily L j T).schemeAt t).IdealSheafData)
          (b : Bool),
          (∀ t ≤ ((canonicalAlgorithmRules hres).divisorFamily L j T).length,
              IsSmoothDivisor (((canonicalAlgorithmRules hres).divisorFamily L j T).projectionToSpec t) (D t)) ∧
          D 0 = (T.boundary.get ⟨j, hj⟩).comap
              ((canonicalAlgorithmRules hres).divisorFamily L j T).isoZero.hom ∧
          (∀ t < ((canonicalAlgorithmRules hres).divisorFamily L j T).length,
              ((((canonicalAlgorithmRules hres).divisorFamily L j T).center t).support :
                  Set ↥(((canonicalAlgorithmRules hres).divisorFamily L j T).schemeAt t)) ⊆
                ((D t).support : Set ↥(((canonicalAlgorithmRules hres).divisorFamily L j T).schemeAt t))) ∧
          (b = true →
            0 < ((canonicalAlgorithmRules hres).divisorFamily L j T).length ∧
            IsOpen (⇑(D 0).subschemeι ⁻¹'
              (((((canonicalAlgorithmRules hres).divisorFamily L j T).center 0).support :
                Set ↥(((canonicalAlgorithmRules hres).divisorFamily L j T).schemeAt 0)))) ∧
            D 1 = (D 0).comap (((canonicalAlgorithmRules hres).divisorFamily L j T).transitionMapSucc 0)) ∧
          (∀ t < ((canonicalAlgorithmRules hres).divisorFamily L j T).length, (b = true → t ≠ 0) →
              D (t + 1) =
                strictTransform (((canonicalAlgorithmRules hres).divisorFamily L j T).transitionMapSucc t)
                  (((canonicalAlgorithmRules hres).divisorFamily L j T).center t) (D t)) ∧
          (orderAtLeastLocus ((canonicalAlgorithmRules hres).divisorFamily L j T).lastIdeal T.mult ∩
              ((D ((canonicalAlgorithmRules hres).divisorFamily L j T).length).support :
                Set ↥(((canonicalAlgorithmRules hres).divisorFamily L j T).schemeAt
                  ((canonicalAlgorithmRules hres).divisorFamily L j T).length)) = ∅) ∧
          (∀ t < ((canonicalAlgorithmRules hres).divisorFamily L j T).length, (b = true → t ≠ 0) →
            ∃ J : (D t).subscheme.IdealSheafData,
              NonzeroOnComponents J ∧
              (∀ x : ↥(D t).subscheme,
                  (D t).subschemeι x ∉
                      ((canonicalAlgorithmRules hres).divisorFamily L j T).otherBoundaryLocus j t →
                    ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                      J.comap V.ι =
                        ((((canonicalAlgorithmRules hres).divisorFamily L j T).ideal t).comap
                          (D t).subschemeι).comap V.ι) ∧
              PrincipalizationCertificate (D t).subscheme
                ((D t).subschemeι ≫ ((canonicalAlgorithmRules hres).divisorFamily L j T).projectionToSpec t) J T.mult
                (⇑(D t).subschemeι ⁻¹'
                  ((canonicalAlgorithmRules hres).divisorFamily L j T).otherBoundaryLocus j t)
                ((((canonicalAlgorithmRules hres).divisorFamily L j T).center t).comap (D t).subschemeι)) := by
  intro T hV hdim hO hD hj
  have hNoe : AlgebraicGeometry.IsNoetherian T.scheme :=
    DivisorReduction.isNoetherian_scheme_of_isAdmissible T hV
  show HasSmoothDivisorTransforms T j hj ((canonicalAlgorithmRules hres).divisorFamily L j T)
  rw [divisorFamily_canonicalAlgorithmRules_eq_divisorReductionSeq hres L j T]
  by_cases hcs : orderAtLeastLocus T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [DivisorReduction.divisorReductionSeq_eq_empty_of_orderAtLeastLocus_eq_empty hres blowupPreservesNoetherian T
      (fun S _ => L S) j hj hcs]
    exact divisorReductionShape_of_orderAtLeastLocus_empty j hj
      (emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary)
      (emptyMarkedSequenceOfBlowups_length T.objSpec T.ideal T.mult T.boundary)
      (hshapeImpl.isSmoothDivisor_boundary_comap T hV j hj
        (emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary)) hcs
  · have hcoNE : (orderAtLeastLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases DivisorReduction.divisorReductionSeq_eq_ambientBlowupSeq_or_prepend hres hfacts L j T hV hj hO hD hcs with
      ⟨htop, hpr, hmk0, heq⟩ | ⟨hNeInProof, hb, hpr, hmk0, heq⟩
    · have hvl : (DivisorReduction.restrictToDivisor T j hj).IsAdmissibleImpl :=
        hfacts.valid_lowerTop T hV hO hD j hj htop
      have hdimlow : (DivisorReduction.restrictToDivisor T j hj).dim < n :=
        lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcoNE j hj
          (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T)) hdim
      have hfin : orderAtLeastLocus ((L (DivisorReduction.restrictToDivisor T j hj)).ideal
          (L (DivisorReduction.restrictToDivisor T j hj)).length) T.mult = ∅ := by
        have hr := hL.resolvesImpl (DivisorReduction.restrictToDivisor T j hj) hvl hdimlow
        rw [MarkedSequenceOfBlowups.isResolution_iff, MarkedSequenceOfBlowups.lastIdeal_eq] at hr
        exact hr
      rw [heq hmk0]
      exact divisorReductionShape_ambientBlowupSeq hres hfacts hshapeImpl T hV hO hD j hj htop hvl
        (L (DivisorReduction.restrictToDivisor T j hj)) hpr hmk0
        (fun t ht => hL.cert (DivisorReduction.restrictToDivisor T j hj) hvl hdimlow t ht) hfin
    · have hvl : (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissibleImpl :=
        hfacts.valid_lowerPre T hV hO hD j hj hNeInProof
      have hdimlow : (DivisorReduction.restrictTwistedToDivisor T j hj).dim < n :=
        lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcoNE j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj)) hdim
      have hfin : orderAtLeastLocus ((L (DivisorReduction.restrictTwistedToDivisor T j hj)).ideal
          (L (DivisorReduction.restrictTwistedToDivisor T j hj)).length) T.mult = ∅ := by
        have hr := hL.resolvesImpl (DivisorReduction.restrictTwistedToDivisor T j hj) hvl hdimlow
        rw [MarkedSequenceOfBlowups.isResolution_iff, MarkedSequenceOfBlowups.lastIdeal_eq] at hr
        exact hr
      rw [heq hmk0]
      exact divisorReductionShape_prependedAmbientBlowupSeq hres hfacts hshapeImpl T hV hO hD j hj hNeInProof hb hvl
        (L (DivisorReduction.restrictTwistedToDivisor T j hj)) hpr hmk0
        (fun t ht => hL.cert (DivisorReduction.restrictTwistedToDivisor T j hj) hvl hdimlow t ht) hfin

end FunctorialResolution

end
