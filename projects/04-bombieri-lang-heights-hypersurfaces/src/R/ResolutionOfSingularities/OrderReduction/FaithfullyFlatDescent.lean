import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.ResolutionOfSingularities.OrderReduction.IsMaxContactHypersurface
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.OrderReduction.TunedSheafBasic
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionAlgorithm
import R.ResolutionOfSingularities.OrderReduction.MarkedBlowupSequenceBoundary
import R.ResolutionOfSingularities.OrderReduction.CoverMapSurjective
import R.ResolutionOfSingularities.OrderReduction.BlowupSeqComparison
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.MaxContactResolution
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.OrderReduction.MaxContactCover
import R.ResolutionOfSingularities.OrderReduction.MaxContactCoverProperties
import R.ResolutionOfSingularities.OrderReduction.BoundarySeparationBaseChange
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

theorem IsStrictPullbackBlowupSeq.congr_homImpl {X' X : Scheme.{u}} {g g' : X' ⟶ X}
    {t : SequenceOfBlowups X'} {s : SequenceOfBlowups X} (h : IsStrictPullbackBlowupSeq g t s) (hg : g = g') :
    IsStrictPullbackBlowupSeq g' t s := by
  subst hg
  exact h

theorem IsStrictPullbackBlowupSeq.congr_sourceSeq {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : SequenceOfBlowups X'} {s : SequenceOfBlowups X} (h : IsStrictPullbackBlowupSeq g t s) (ht : t = t') :
    IsStrictPullbackBlowupSeq g t' s := by
  subst ht
  exact h

theorem IsStrictPullbackBlowupSeq.isStrictPullbackBlowupSeq {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : SequenceOfBlowups X'} {s s' : SequenceOfBlowups X} (h : IsStrictPullbackBlowupSeq g t s) (hs : s = s') :
    IsStrictPullbackBlowupSeq g t s' := by
  subst hs
  exact h

theorem IsStrictPullbackBlowupSeq.baseChange_of_comp {Q Y X : Scheme.{u}} {φ : Q ⟶ Y} {h : Y ⟶ X}
    [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.Flat h]
    {u : SequenceOfBlowups Q} {s : SequenceOfBlowups X}
    (hu : IsStrictPullbackBlowupSeq (φ ≫ h) u s) :
    IsStrictPullbackBlowupSeq φ u (s.baseChangeImpl_2 h) := by
  have ht : IsStrictPullbackBlowupSeq h (s.baseChangeImpl_2 h) s :=
    isStrictPullbackSequenceOfBlowups_baseChange s h
  have hw : IsStrictPullbackBlowupSeq φ ((s.baseChangeImpl_2 h).baseChangeImpl_2 φ) (s.baseChangeImpl_2 h) :=
    isStrictPullbackSequenceOfBlowups_baseChange (s.baseChangeImpl_2 h) φ
  have hwc : IsStrictPullbackBlowupSeq (φ ≫ h) ((s.baseChangeImpl_2 h).baseChangeImpl_2 φ) s := hw.comp ht
  exact hw.of_isomorphic_pullback (hwc.isomorphicImpl hu)

theorem comap_ne_top_iff_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.Surjective f] (J : Y.IdealSheafData) :
    J.comap f ≠ ⊤ ↔ J ≠ ⊤ := by
  have hsurj : Function.Surjective f.base := AlgebraicGeometry.Surjective.surj
  have htop : (⊤ : Y.IdealSheafData).comap f = ⊤ := by simp
  have hpre : ((J.comap f).support : Set ↥X) = f.base ⁻¹' ((J.support : Set ↥Y)) := by simp
  have hbot : J.support = ⊥ → J = ⊤ := by simp
  constructor
  · intro h hJImpl
    apply h
    rw [hJImpl, htop]
  · intro hJImpl h
    apply hJImpl
    apply hbot
    apply SetLike.ext'
    have hsupp : ((J.support : Set ↥Y)) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ ((J.comap f).support : Set ↥X) := by
        rw [hpre]
        exact Set.mem_preimage.mpr hy
      rw [h] at hx
      simp at hx
    simpa using hsupp

namespace MaxContactFunctoriality

theorem isMaxContactHypersurface_of_triple_eq {T₁ T₂ : MarkedIdealWithBoundary.{u}} (hT : T₁ = T₂)
    (algebraicGeometryLocallyOfFinite_3 : AlgebraicGeometry.LocallyOfFiniteType T₁.objSpec)
    (algebraicGeometryLocallyOfFinite_4 : AlgebraicGeometry.LocallyOfFiniteType T₂.objSpec)
    (H₁ : T₁.scheme.IdealSheafData) (H₂ : T₂.scheme.IdealSheafData) (hH : HEq H₁ H₂)
    (h : haveI := algebraicGeometryLocallyOfFinite_4;
      IsMaxContactHypersurface T₂.base T₂.objSpec T₂.ideal T₂.mult H₂) :
    haveI := algebraicGeometryLocallyOfFinite_3;
      IsMaxContactHypersurface T₁.base T₁.objSpec T₁.ideal T₁.mult H₁ := by
  subst hT
  have hHe : H₁ = H₂ := eq_of_heq hH
  subst hHe
  exact h

theorem inStrictNormalCrossingPosition_of_triple_eq {T₁ T₂ : MarkedIdealWithBoundary.{u}} (hT : T₁ = T₂)
    (L₁ : List T₁.scheme.IdealSheafData) (L₂ : List T₂.scheme.IdealSheafData) (hL : HEq L₁ L₂)
    (h : InStrictNormalCrossingPosition T₂.objSpec L₂) :
    InStrictNormalCrossingPosition T₁.objSpec L₁ := by
  subst hT
  have hLe : L₁ = L₂ := eq_of_heq hL
  subst hLe
  exact h

theorem orderAtLeastLocusEqEmpty (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) {Y : Scheme.{u}}
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hemp : orderAtLeastLocus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    orderAtLeastLocus (T.ideal.comap h) T.mult = (∅ : Set ↥Y) := by
  have hcz : CharZero T.base := by
    cases hvImpl
    assumption
  have hsmImpl : AlgebraicGeometry.Smooth T.objSpec := by
    cases hvImpl
    assumption
  rw [orderAtLeastLocusEqBase T.base T.objSpec h T.ideal T.mult, hemp, Set.preimage_empty]

private theorem derivedTriple_dim_le (hstar : _root_.FunctorialResolution.MaxContactCoverProperties.{u})
    (S : MarkedIdealWithBoundary.{u}) (hV : S.IsAdmissibleImpl)
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (MaxContactCoverData.derivedTriple S s hft extra keep).dim ≤ S.dim :=
  hstar.schemeDim_level_le S hV s.toMarkedSequenceOfBlowups s.length le_rfl

private theorem appendLowerDimReduction_congr_of_dim_le (hstar : _root_.FunctorialResolution.MaxContactCoverProperties.{u})
    (hinv : ComapIsoInvariance.{u})
    (A : ℕ → PrincipalizationAssignment.{u}) (T₁ T₂ : MarkedIdealWithBoundary.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : MarkedIdealWithBoundary.{u}) (hV : S.IsAdmissibleImpl) (hS : S.dim ≤ T₁.dim)
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep nImpl : ℕ) :
    MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T₁ (lowerDimensionalFamily A T₁) S s extra keep nImpl =
      MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T₂ (lowerDimensionalFamily A T₂) S s extra keep nImpl := by
  by_cases hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.objSpec)
  · have h1 : (MaxContactCoverData.derivedTriple S s hft extra keep).dim ≤ T₁.dim :=
      le_trans (derivedTriple_dim_le hstar S hV s hft extra keep) hS
    exact (MaxContactCoverData.appendLowerDimReduction_eq_concatOfIsMarked hinv T₁ (lowerDimensionalFamily A T₁) S s extra keep nImpl
        hft h1).trans
      (MaxContactCoverData.appendLowerDimReduction_eq_concatOfIsMarked hinv T₂ (lowerDimensionalFamily A T₂) S s extra keep nImpl
        hft (le_trans h1 hdim)).symm
  · exact (MaxContactCoverData.appendLowerDimReduction_of_not_locallyOfFiniteType hinv T₁ (lowerDimensionalFamily A T₁) S s extra
        keep nImpl hft).trans
      (MaxContactCoverData.appendLowerDimReduction_of_not_locallyOfFiniteType hinv T₂ (lowerDimensionalFamily A T₂) S s extra
        keep nImpl hft).symm

private theorem separateBoundary_congr_of_dim_le (hstar : _root_.FunctorialResolution.MaxContactCoverProperties.{u})
    (hinv : ComapIsoInvariance.{u})
    (A : ℕ → PrincipalizationAssignment.{u}) (T₁ T₂ : MarkedIdealWithBoundary.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : MarkedIdealWithBoundary.{u}) (hV : S.IsAdmissibleImpl) (hS : S.dim ≤ T₁.dim) (j : ℕ) :
    MaxContactReduction.separateBoundary hinv T₁ (lowerDimensionalFamily A T₁) S j =
      MaxContactReduction.separateBoundary hinv T₂ (lowerDimensionalFamily A T₂) S j := by
  induction j with
  | zero =>
    rw [MaxContactCoverData.separateBoundary_zero hinv T₁ (lowerDimensionalFamily A T₁) S,
      MaxContactCoverData.separateBoundary_zero hinv T₂ (lowerDimensionalFamily A T₂) S]
  | succ n ih =>
    rw [MaxContactCoverData.separateBoundary_succ hinv T₁ (lowerDimensionalFamily A T₁) S n,
      MaxContactCoverData.separateBoundary_succ hinv T₂ (lowerDimensionalFamily A T₂) S n, ih]
    exact appendLowerDimReduction_congr_of_dim_le hstar hinv A T₁ T₂ hdim S hV hS
      (MaxContactReduction.separateBoundary hinv T₂ (lowerDimensionalFamily A T₂) S n) [] 0 n

theorem reduceAlongHypersurface_congr_of_dim_le (hstar : _root_.FunctorialResolution.MaxContactCoverProperties.{u})
    (hinv : ComapIsoInvariance.{u})
    (A : ℕ → PrincipalizationAssignment.{u}) (T₁ T₂ : MarkedIdealWithBoundary.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : MarkedIdealWithBoundary.{u}) (hV : S.IsAdmissibleImpl) (hS : S.dim ≤ T₁.dim)
    (H : S.scheme.IdealSheafData) :
    MaxContactReduction.reduceAlongHypersurface hinv T₁ (lowerDimensionalFamily A T₁) S H =
      MaxContactReduction.reduceAlongHypersurface hinv T₂ (lowerDimensionalFamily A T₂) S H := by
  rw [MaxContactCoverData.reduceAlongHypersurface_eq_appendLowerDimReduction hinv T₁ (lowerDimensionalFamily A T₁) S H,
    MaxContactCoverData.reduceAlongHypersurface_eq_appendLowerDimReduction hinv T₂ (lowerDimensionalFamily A T₂) S H,
    separateBoundary_congr_of_dim_le hstar hinv A T₁ T₂ hdim S hV hS S.boundary.length]
  exact appendLowerDimReduction_congr_of_dim_le hstar hinv A T₁ T₂ hdim S hV hS _ _ S.boundary.length 0

theorem reduceAlongHypersurface_toSequenceOfBlowups_heq (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : (S : MarkedIdealWithBoundary.{u}) → S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2)
    {S₁ S₂ : MarkedIdealWithBoundary.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (MaxContactReduction.reduceAlongHypersurface hinv T rc S₁ H₁).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactReduction.reduceAlongHypersurface hinv T rc S₂ H₂).toMarkedSequenceOfBlowups.toSequenceOfBlowups := by
  subst hS
  have hHe : H₁ = H₂ := eq_of_heq hH
  subst hHe
  exact HEq.refl _

def MarkingDescends (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → PrincipalizationAssignment.{u}) : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T) (d : BlowupSequenceData T.scheme),
    IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl T h.valid)
        (MaxContactCoverData.coverMarkedBlowupData T h.valid hinv (lowerDimensionalFamily A T)).toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux →
      d.IsMarked T.objSpec T.ideal T.mult T.boundary

def CoverFaithfullyFlat (P : ℕ → Prop) : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T),
    AlgebraicGeometry.Surjective (MaxContactCoverData.coverMapImpl T h.valid) ∧
      AlgebraicGeometry.Flat (MaxContactCoverData.coverMapImpl T h.valid)

def DropTrivialBoundaryAdmissible : Prop :=
  ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → (MaxContactReduction.dropTrivialBoundary T).IsAdmissibleImpl

def MarkedOfMarkedDropTrivialBoundary : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → ∀ d : BlowupSequenceData T.scheme,
    d.IsMarked T.objSpec T.ideal T.mult (MaxContactReduction.dropTrivialBoundary T).boundary →
      d.IsMarked T.objSpec T.ideal T.mult T.boundary

theorem markingDescends_2 {hinv : ComapIsoInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → PrincipalizationAssignment.{u}} {B : PrincipalizationAssignment.{u}}
    (hd : DescentHypotheses hinv P A B) : MarkingDescends hinv P A := by
  intro T h d hpb
  have hm : d.IsMarked T.objSpec (MaxContactCoverData.schemeIdealSheafData T h.valid)
      (MaxContactCoverData.tunedMult T) T.boundary := hd.isMarked T h d hpb
  exact ((isMarked_balancedTunedIdeal_iff_and_orderAtLeastLocus_eq hinv P A B hd T h d).1).mpr hm

theorem coverFaithfullyFlat_2 {hinv : ComapIsoInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → PrincipalizationAssignment.{u}} {B : PrincipalizationAssignment.{u}}
    (hd : DescentHypotheses hinv P A B) : CoverFaithfullyFlat.{u} P := by
  intro T h
  exact ⟨hd.surjective_coverMap T h, hd.flat_coverMap T h⟩

theorem dropTrivialBoundaryAdmissible {hinv : ComapIsoInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → PrincipalizationAssignment.{u}} {B : PrincipalizationAssignment.{u}}
    (hd : DescentHypotheses hinv P A B) : DropTrivialBoundaryAdmissible.{u} := by
  intro T hT
  exact hd.valid_trim T hT

theorem markedOfMarkedDropTrivialBoundary {hinv : ComapIsoInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → PrincipalizationAssignment.{u}} {B : PrincipalizationAssignment.{u}}
    (hd : DescentHypotheses hinv P A B) : MarkedOfMarkedDropTrivialBoundary.{u} := by
  intro T hvImpl d hm
  exact hd.isMarked_of_trim T hvImpl d T.ideal T.mult hm

theorem OrderReductionHypotheses.maxContactFunctorialityDropTrivial {P : ℕ → Prop} {T : MarkedIdealWithBoundary.{u}} (h : OrderReductionHypotheses P T)
    (htv : DropTrivialBoundaryAdmissible.{u}) : OrderReductionHypotheses P (MaxContactReduction.dropTrivialBoundary T) := by
  refine ⟨?_, ?_, ?_, htv T h.valid⟩
  · exact h.dim_prop
  · exact h.orderLE
  · exact h.coSupport_nonempty

theorem exists_isStrictPullback_cover_dropTrivialBoundary {hinv : ComapIsoInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → PrincipalizationAssignment.{u}} (hstar : MaxContactCoverProperties hinv P A)
    (hdesc : MarkingDescends hinv P A) (htv : DropTrivialBoundaryAdmissible.{u}) (htm : MarkedOfMarkedDropTrivialBoundary.{u})
    (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T) :
    ∃ d : BlowupSequenceData T.scheme,
      IsStrictPullbackBlowupSeq
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) (h.maxContactFunctorialityDropTrivial htv).valid)
          (MaxContactCoverData.coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) (h.maxContactFunctorialityDropTrivial htv).valid hinv
            (lowerDimensionalFamily A (MaxContactReduction.dropTrivialBoundary T))).toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux ∧
        (maxContactPrincipalization hinv A T).toSequenceOfBlowups = d.toSequenceOfBlowupsAux := by
  obtain ⟨d0, hd0Impl⟩ := hstar.descendsImpl (MaxContactReduction.dropTrivialBoundary T) (h.maxContactFunctorialityDropTrivial htv)
  obtain ⟨d, hdsome⟩ :=
    MaxContactCoverData.exists_descendStrictPullback_eq_some
      (T := MaxContactReduction.dropTrivialBoundary T)
      (S := MaxContactCoverData.coverTriple (MaxContactReduction.dropTrivialBoundary T) (h.maxContactFunctorialityDropTrivial htv).valid)
      (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) (h.maxContactFunctorialityDropTrivial htv).valid)
      (MaxContactCoverData.coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) (h.maxContactFunctorialityDropTrivial htv).valid hinv
        (lowerDimensionalFamily A (MaxContactReduction.dropTrivialBoundary T)))
      ⟨d0, hd0Impl⟩
  have hpb : IsStrictPullbackBlowupSeq
      (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) (h.maxContactFunctorialityDropTrivial htv).valid)
      (MaxContactCoverData.coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) (h.maxContactFunctorialityDropTrivial htv).valid hinv
        (lowerDimensionalFamily A (MaxContactReduction.dropTrivialBoundary T))).toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux :=
    MaxContactCoverData.isStrictPullbackBlowupSeq_of_descendStrictPullback_eq_some _ _ hdsome
  have hm0 : d.IsMarked (MaxContactReduction.dropTrivialBoundary T).objSpec (MaxContactReduction.dropTrivialBoundary T).ideal
      (MaxContactReduction.dropTrivialBoundary T).mult (MaxContactReduction.dropTrivialBoundary T).boundary :=
    hdesc (MaxContactReduction.dropTrivialBoundary T) (h.maxContactFunctorialityDropTrivial htv) d hpb
  have hm : d.IsMarked T.objSpec T.ideal T.mult T.boundary := htm T h.valid d hm0
  refine ⟨d, hpb, ?_⟩
  rw [maxContactPrincipalization_apply,
    MaxContactCoverData.reduceOrder_eq_asMarkedSeq hinv T (lowerDimensionalFamily A T) h.valid h.orderAtLeastLocus_ne_empty
      (h.maxContactFunctorialityDropTrivial htv).valid d hdsome]
  exact MaxContactCoverData.asMarkedSeq_toSequenceOfBlowups T d hm

theorem isStrictPullbackBlowupSeqEqToHom (hinv : ComapIsoInvariance.{u})
    (A : ℕ → PrincipalizationAssignment.{u}) {T₁ T₂ : MarkedIdealWithBoundary.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.IsAdmissibleImpl) (hv₂ : T₂.IsAdmissibleImpl) (d : BlowupSequenceData T₁.scheme) {Z : Scheme.{u}}
    (ψ : T₂.scheme ⟶ Z) (w : SequenceOfBlowups Z)
    (hcrit : ∀ e : BlowupSequenceData T₂.scheme,
      IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl T₂ hv₂)
          (MaxContactCoverData.coverMarkedBlowupData T₂ hv₂ hinv (lowerDimensionalFamily A T₂)).toSequenceOfBlowupsAux e.toSequenceOfBlowupsAux →
        IsStrictPullbackBlowupSeq ψ e.toSequenceOfBlowupsAux w)
    (hd : IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl T₁ hv₁)
      (MaxContactCoverData.coverMarkedBlowupData T₁ hv₁ hinv (lowerDimensionalFamily A T₁)).toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) :
    IsStrictPullbackBlowupSeq (eqToHom (congrArg MarkedIdealWithBoundary.scheme hT) ≫ ψ) d.toSequenceOfBlowupsAux w := by
  cases hT
  have h : IsStrictPullbackBlowupSeq ψ d.toSequenceOfBlowupsAux w := hcrit d hd
  refine h.congr_homImpl ?_
  simp

end MaxContactFunctoriality

end FunctorialResolution

end
