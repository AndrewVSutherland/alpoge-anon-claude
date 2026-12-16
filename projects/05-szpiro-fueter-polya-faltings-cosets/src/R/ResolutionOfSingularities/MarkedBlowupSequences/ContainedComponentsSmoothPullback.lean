import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.SmoothPullbackCompatibility
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientBlowupSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientEmbedding
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionNonincreasing
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

namespace DivisorReduction

theorem smooth_of_isPullback (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) (hpb : IsPullback σ' ψ φ σ) (hφ : AlgebraicGeometry.Smooth φ) :
    AlgebraicGeometry.Smooth ψ :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hpb hφ

theorem comapNeTop_4 (X Y : Scheme.{u}) (h : Y ⟶ X)
    [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData) (hZImpl : Z ≠ ⊤) : Z.comap h ≠ ⊤ := by
  intro hc
  have hsupp : ((Z.comap h).support : Set Y) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_eq_empty (Z.comap h)).1 hc
  have hNeInProof : ((Z.support : Set X)).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun he =>
      hZImpl ((AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_eq_empty Z).2 he)
  obtain ⟨x, hx⟩ := hNeInProof
  obtain ⟨y, rfl⟩ := AlgebraicGeometry.Surjective.surj (f := h) x
  have hy0 : y ∉ ((Z.comap h).support : Set Y) := by
    rw [hsupp]
    simp
  have hy : FunctorialResolution.stalkIdeal (Z.comap h) y = ⊤ := by
    by_contra hcon
    exact hy0 ((FunctorialResolution.mem_support_iff_stalkIdeal_ne_top _ _).2 hcon)
  rw [FunctorialResolution.stalkIdeal_comap] at hy
  have hxneImpl : FunctorialResolution.stalkIdeal Z (h.base y) ≠ ⊤ :=
    (FunctorialResolution.mem_support_iff_stalkIdeal_ne_top _ _).1 hx
  have hle := IsLocalRing.le_maximalIdeal hxneImpl
  have hsub := (Ideal.map_mono (f := (h.stalkMap y).hom) hle).trans
    (IsLocalRing.map_maximalIdeal_le (h.stalkMap y).hom)
  rw [hy] at hsub
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hsub)

theorem orderAtLeastLocus_comap_of_smooth (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.objSpec = q) (m : ℕ) :
    orderAtLeastLocus (T.ideal.comap h) m = ⇑h ⁻¹' orderAtLeastLocus T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.objSpec := hV.smooth
  exact FunctorialResolution.orderAtLeastLocusEqBase T.base T.objSpec h T.ideal m

private theorem withBoundary_withBoundary (T : MarkedIdealWithBoundary.{u})
    (E F : List T.scheme.IdealSheafData) :
    (T.withBoundary E).withBoundary F = T.withBoundary F := rfl

private theorem isAdmissible_of_withBoundary_isAdmissible (S : MarkedIdealWithBoundary.{u})
    (E : List S.scheme.IdealSheafData) (hBEImpl : MarkedIdealWithBoundary.SameNontrivialBoundary S.boundary E)
    (hV : (S.withBoundary E).IsAdmissibleImpl) : S.IsAdmissibleImpl := by
  have h1 : ((S.withBoundary E).withBoundary S.boundary).IsAdmissibleImpl :=
    MarkedIdealWithBoundary.validOfSameNontrivialBoundary _ _ hV hBEImpl.symm
  rw [withBoundary_withBoundary, MarkedIdealWithBoundary.withBoundary_self] at h1
  exact h1

theorem isAdmissible_pullbackAlong_of_withBoundary_isAdmissible :
    ∀ (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
        ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl → (T.pullbackAlong Y q h).IsAdmissibleImpl := by
  intro T Y q h E' hBEImpl hV
  exact isAdmissible_of_withBoundary_isAdmissible (T.pullbackAlong Y q h) E' hBEImpl hV

theorem containedComponentsIdeal_pullbackAlong_of_isAdmissible_pullbackAlong
    {hres : StrictTransformIsBlowupOfClosedSubscheme.{u}} {hno : BlowupPreservesNoetherian.{u}}
    (hfacts : DivisorReductionTerminationProperties hres hno)
    (hvbr : ∀ (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
        ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl → (T.pullbackAlong Y q h).IsAdmissibleImpl) :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.objSpec = q →
        ∀ (E' : List Y.IdealSheafData),
          MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hjE : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
            ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl →
              containedComponentsIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE =
                (containedComponentsIdeal T j hj).comap h := by
  intro T hV Y q h hsmImpl hq E' hBEImpl j hj hjE htake hV'
  have : AlgebraicGeometry.Smooth h := hsmImpl
  have hj' : j < (T.pullbackAlong Y q h).boundary.length := by
    simpa [MarkedIdealWithBoundary.pullbackAlong_boundary] using hj
  have hVal : (T.pullbackAlong Y q h).IsAdmissibleImpl := hvbr T Y q h E' hBEImpl hV'
  rw [containedComponentsIdeal_withBoundary T j Y q h E' hjE hj' htake]
  exact hfacts.preIdeal_pullbackAlong T hV Y q h hq hVal j hj hj'

theorem containedComponentsIdeal_pullbackAlong_of_smooth_2 {hres : StrictTransformIsBlowupOfClosedSubscheme.{u}}
    {hno : BlowupPreservesNoetherian.{u}} (hfacts : DivisorReductionTerminationProperties hres hno) :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.objSpec = q →
        ∀ (E' : List Y.IdealSheafData),
          MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hjE : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
            ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl →
              containedComponentsIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE =
                (containedComponentsIdeal T j hj).comap h :=
  containedComponentsIdeal_pullbackAlong_of_isAdmissible_pullbackAlong hfacts
    isAdmissible_pullbackAlong_of_withBoundary_isAdmissible

end DivisorReduction

end FunctorialResolution
