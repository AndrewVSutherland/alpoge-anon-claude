import Mathlib
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceDescentDatum
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.ResolutionOfSingularities.OrderReduction.IsMaxContactHypersurface
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.FiniteKrullDim
import R.ResolutionOfSingularities.OrderReduction.ConcatComparisonMap
import R.ResolutionOfSingularities.OrderReduction.LowerDimReductionSmoothPullback
import R.ResolutionOfSingularities.OrderReduction.CoverMapSurjective
import R.ResolutionOfSingularities.OrderReduction.MaxContactGeometryHypotheses
import R.ResolutionOfSingularities.OrderReduction.CoverMaxContactIdeal
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.CoverTriple
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.OrderReduction.EmptyOrderLocusAfterReduction
import R.ResolutionOfSingularities.OrderReduction.MaxContactCover
import R.ResolutionOfSingularities.OrderReduction.MaxContactCoverProperties
import R.ResolutionOfSingularities.OrderReduction.BoundarySeparationBaseChange
import R.ResolutionOfSingularities.OrderReduction.MaxContactHypersurfaceTransform
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

def CharZeroSchemeCondition_2 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] {P P' : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (q : P' ⟶ P) [AlgebraicGeometry.Etale q]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) (H : P.IdealSheafData),
    IsMaxContactHypersurface k p A μ H →
      IsMaxContactHypersurface k (q ≫ p) (A.comap q) μ (H.comap q)

namespace MaxContactCoverDescent

private theorem morphismProperty_pullback_fst_self {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.fst g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g).flip hg

private theorem morphismProperty_pullback_snd_self {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.snd g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g) hg

private theorem morphismProperty_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ Z)
    (Q : MorphismProperty Scheme.{u}) (hQ : Q.IsStableUnderComposition) (hf : Q f) (hp : Q p) :
    Q (f ≫ p) :=
  hQ.comp_mem f p hf hp

private theorem map_comap_map_comap_eq_of_comp_eq {W X Y : Scheme.{u}} (a b : W ⟶ X) (g : X ⟶ Y)
    (hab : a ≫ g = b ≫ g) (L : List Y.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L)
      = List.map (fun D : X.IdealSheafData => D.comap b)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L) := by
  induction L with
  | nil => simp
  | cons D L ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      have hD : D.comap (a ≫ g) = D.comap (b ≫ g) := by rw [hab]
      simpa using hD

private theorem heq_reduceAlongHypersurface_of_eq (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : (S : MarkedIdealWithBoundary.{u}) → S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2)
    {S₁ S₂ : MarkedIdealWithBoundary.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (MaxContactReduction.reduceAlongHypersurface hinv T rc S₁ H₁).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactReduction.reduceAlongHypersurface hinv T rc S₂ H₂).toMarkedSequenceOfBlowups.toSequenceOfBlowups := by
  subst hS
  have hEqImpl : H₁ = H₂ := eq_of_heq hH
  subst hEqImpl
  rfl

private theorem inStrictNormalCrossingPosition_comap_boundary (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u})
    (S' : MarkedIdealWithBoundary.{u})
    (hV : S'.IsAdmissibleImpl) {Y : Scheme.{u}} (f : Y ⟶ S'.scheme)
    (hf : AlgebraicGeometry.Smooth f)
    (hq : AlgebraicGeometry.QuasiCompact (f ≫ S'.objSpec)) :
    InStrictNormalCrossingPosition (f ≫ S'.objSpec)
      (List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary) := by
  have := hf
  have := hq
  have hpb := hinImpl.valid_pullbackAlong S' hV Y (f ≫ S'.objSpec) f rfl
  have hs : (S'.pullbackAlong Y (f ≫ S'.objSpec) f).objSpec = f ≫ S'.objSpec :=
    MarkedIdealWithBoundary.pullbackAlong_structureMorphism S' Y (f ≫ S'.objSpec) f
  have hb : (S'.pullbackAlong Y (f ≫ S'.objSpec) f).boundary
      = List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary :=
    MarkedIdealWithBoundary.pullbackAlong_boundary S' Y (f ≫ S'.objSpec) f
  have hsnc := hpb.sncImpl
  rw [hs, hb] at hsnc
  exact hsnc

private theorem isStrictPullbackBlowupSeq_reduceAlongHypersurface_pullback (hstar : MaxContactCoverProperties.{u})
    (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u})
    (hmcImpl : BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned.{u}) (hsap : BoundarySeparationBaseChange.MaxContactHypersurfaceSmoothPullback.{u})
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u})
    (hspec : ∀ j : ℕ, IsBoundaryDivisorReduction P j (A j) B)
    (T : MarkedIdealWithBoundary.{u}) (hPdimT : P T.dim)
    (S : MarkedIdealWithBoundary.{u}) (hSV : S.IsAdmissibleImpl)
    (hSO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hSdim : S.dim ≤ T.dim) (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.objSpec],
      IsMaxContactHypersurface S.base S.objSpec S.ideal S.mult H)
    (hHsnc : InStrictNormalCrossingPosition S.objSpec [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (hqsmooth : AlgebraicGeometry.Smooth q) (hqflat : AlgebraicGeometry.Flat q)
    (hqSu : AlgebraicGeometry.Surjective q) (hqEt : AlgebraicGeometry.Etale q)
    [AlgebraicGeometry.QuasiCompact (q ≫ S.objSpec)]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ S.objSpec)]
    (H' : X'.IdealSheafData)
    (hadm' : IsMaxContactHypersurface S.base (q ≫ S.objSpec) (S.ideal.comap q) S.mult H')
    (hsnc' : InStrictNormalCrossingPosition (q ≫ S.objSpec) [H']) :
    IsStrictPullbackBlowupSeq q
      (MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S')
        (LowerDimReductionPullback.pullbackTriple S q) H').toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S') S H).toMarkedSequenceOfBlowups.toSequenceOfBlowups := by
  have := hqsmooth
  have := hqflat
  have := hqSu
  have := hqEt
  have hNS : AlgebraicGeometry.IsNoetherian S.scheme := hSV.isNoetherianImpl
  have hLNS : AlgebraicGeometry.IsLocallyNoetherian S.scheme := inferInstance
  have hV' : (LowerDimReductionPullback.pullbackTriple S q).IsAdmissibleImpl :=
    hinImpl.valid_pullbackAlong S hSV X' (q ≫ S.objSpec) q rfl
  have hdim' : (LowerDimReductionPullback.pullbackTriple S q).dim ≤ T.dim :=
    le_trans (hinImpl.schemeDim_le_of_etale X' S.scheme q hSV.topologicalKrullDim_lt_top) hSdim
  refine BoundarySeparationBaseChange.isStrictPullbackBlowupSeq_reduceAlongHypersurface hstar hinImpl hmcImpl hsap hinv P hmono A B hspec T hPdimT
    S hSV hSO hSdim H hH hHsnc q hV' hdim' H' ?_ ?_
  · intro _inst
    exact hadm'
  · exact hsnc'

private theorem exists_isStrictPullbackBlowupSeq_reduceAlongHypersurface (hstar : MaxContactCoverProperties.{u})
    (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u})
    (hmcImpl : BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned.{u}) (hsap : BoundarySeparationBaseChange.MaxContactHypersurfaceSmoothPullback.{u})
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u})
    (hspec : ∀ j : ℕ, IsBoundaryDivisorReduction P j (A j) B)
    (T : MarkedIdealWithBoundary.{u}) (hPdimT : P T.dim)
    (S : MarkedIdealWithBoundary.{u}) (hSV : S.IsAdmissibleImpl)
    (hSO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hSdim : S.dim ≤ T.dim)
    (g : S.scheme ⟶ T.scheme)
    (hgEt : AlgebraicGeometry.Etale g) (hgsmooth : AlgebraicGeometry.Smooth g)
    (hgflat : AlgebraicGeometry.Flat g) (hgSu : AlgebraicGeometry.Surjective g)
    (φ : T.scheme ⟶ Spec (CommRingCat.of S.base)) (hgs : S.objSpec = g ≫ φ)
    (JImpl : T.scheme.IdealSheafData) (hgi : S.ideal = JImpl.comap g)
    (EImpl : List T.scheme.IdealSheafData)
    (hgb : S.boundary = List.map (fun D : T.scheme.IdealSheafData => D.comap g) EImpl)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.objSpec],
      IsMaxContactHypersurface S.base S.objSpec S.ideal S.mult H)
    (hHsnc : InStrictNormalCrossingPosition S.objSpec [H]) :
    ∃ d : BlowupSequenceData T.scheme,
      IsStrictPullbackBlowupSeq g
        (MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S') S H).toMarkedSequenceOfBlowups.toSequenceOfBlowups
        d.toSequenceOfBlowupsAux := by
  classical
  have := hSV.charZero
  have := hSV.smooth
  have := hSV.locallyOfFiniteType
  have := hSV.quasiCompactImpl
  have := hgEt
  have := hgsmooth
  have := hgflat
  have := hgSu
  have hNS : AlgebraicGeometry.IsNoetherian S.scheme := hSV.isNoetherianImpl
  have hNSp : TopologicalSpace.NoetherianSpace ↥S.scheme := inferInstance
  have hQCg : AlgebraicGeometry.QuasiCompact g :=
    ⟨fun U _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hcolS : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      a ≫ S.objSpec = b ≫ S.objSpec := by
    intro W a b hab
    rw [hgs, ← Category.assoc, ← Category.assoc, hab]
  have hcolI : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      S.ideal.comap a = S.ideal.comap b := by
    intro W a b hab
    have hD : JImpl.comap (a ≫ g) = JImpl.comap (b ≫ g) := by rw [hab]
    rw [hgi]
    simpa using hD
  have hcolB : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      List.map (fun D : S.scheme.IdealSheafData => D.comap a) S.boundary
        = List.map (fun D : S.scheme.IdealSheafData => D.comap b) S.boundary := by
    intro W a b hab
    rw [hgb]
    exact map_comap_map_comap_eq_of_comp_eq a b g hab EImpl
  have hcol : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      LowerDimReductionPullback.pullbackTriple S a = LowerDimReductionPullback.pullbackTriple S b := by
    intro W a b hab
    simp only [LowerDimReductionPullback.pullbackTriple, MarkedIdealWithBoundary.pullbackAlong]
    rw [hcolS W a b hab, hcolI W a b hab, hcolB W a b hab]
  have hEt1 : AlgebraicGeometry.Etale (pullback.fst g g) :=
    morphismProperty_pullback_fst_self g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hEt2 : AlgebraicGeometry.Etale (pullback.snd g g) :=
    morphismProperty_pullback_snd_self g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hSm1 : AlgebraicGeometry.Smooth (pullback.fst g g) :=
    morphismProperty_pullback_fst_self g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hSm2 : AlgebraicGeometry.Smooth (pullback.snd g g) :=
    morphismProperty_pullback_snd_self g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hSu1 : AlgebraicGeometry.Surjective (pullback.fst g g) :=
    morphismProperty_pullback_fst_self g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hSu2 : AlgebraicGeometry.Surjective (pullback.snd g g) :=
    morphismProperty_pullback_snd_self g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hFl1 : AlgebraicGeometry.Flat (pullback.fst g g) :=
    morphismProperty_pullback_fst_self g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hFl2 : AlgebraicGeometry.Flat (pullback.snd g g) :=
    morphismProperty_pullback_snd_self g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hQ1Impl : AlgebraicGeometry.QuasiCompact (pullback.fst g g) :=
    morphismProperty_pullback_fst_self g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have hQ2Impl : AlgebraicGeometry.QuasiCompact (pullback.snd g g) :=
    morphismProperty_pullback_snd_self g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have hSm1' : AlgebraicGeometry.Smooth (pullback.fst g g) := hSm1
  have hSm2' : AlgebraicGeometry.Smooth (pullback.snd g g) := hSm2
  have hQC1 : AlgebraicGeometry.QuasiCompact (pullback.fst g g ≫ S.objSpec) :=
    morphismProperty_comp (pullback.fst g g) S.objSpec
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have hQC2 : AlgebraicGeometry.QuasiCompact (pullback.snd g g ≫ S.objSpec) :=
    morphismProperty_comp (pullback.snd g g) S.objSpec
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have hLF1 : AlgebraicGeometry.LocallyOfFiniteType (pullback.fst g g ≫ S.objSpec) :=
    morphismProperty_comp (pullback.fst g g) S.objSpec
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have hLF2 : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd g g ≫ S.objSpec) :=
    morphismProperty_comp (pullback.snd g g) S.objSpec
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have hcondImpl : pullback.snd g g ≫ g = pullback.fst g g ≫ g := pullback.condition.symm
  have hstruct : pullback.snd g g ≫ S.objSpec = pullback.fst g g ≫ S.objSpec :=
    hcolS (pullback g g) (pullback.snd g g) (pullback.fst g g) hcondImpl
  have hideal_2 : S.ideal.comap (pullback.snd g g) = S.ideal.comap (pullback.fst g g) :=
    hcolI (pullback g g) (pullback.snd g g) (pullback.fst g g) hcondImpl
  have htriple : LowerDimReductionPullback.pullbackTriple S (pullback.snd g g)
      = LowerDimReductionPullback.pullbackTriple S (pullback.fst g g) :=
    hcol (pullback g g) (pullback.snd g g) (pullback.fst g g) hcondImpl
  have hadm1 : IsMaxContactHypersurface S.base (pullback.fst g g ≫ S.objSpec)
      (S.ideal.comap (pullback.fst g g)) S.mult (H.comap (pullback.fst g g)) :=
    hsap S.base S.scheme S.objSpec (pullback g g) (pullback.fst g g) S.ideal S.mult
      hSV.one_le_mult H hH
  have hadm2 : IsMaxContactHypersurface S.base (pullback.snd g g ≫ S.objSpec)
      (S.ideal.comap (pullback.snd g g)) S.mult (H.comap (pullback.fst g g)) :=
    isMaxContactHypersurface_of_eq_of_eq_of_eq S.base hstruct.symm hideal_2.symm rfl hadm1
  have hVbImpl : (S.withBoundary [H]).IsAdmissibleImpl :=
    { charZero := hSV.charZero
      locallyOfFiniteType := hSV.locallyOfFiniteType
      nonzeroOnComponents := hSV.nonzeroOnComponents
      one_le_mult := hSV.one_le_mult
      quasiCompactImpl := hSV.quasiCompactImpl
      smooth := hSV.smooth
      sncImpl := hHsnc }
  have hsnc1 : InStrictNormalCrossingPosition (pullback.fst g g ≫ S.objSpec) [H.comap (pullback.fst g g)] :=
    inStrictNormalCrossingPosition_comap_boundary hinImpl (S.withBoundary [H]) hVbImpl (pullback.fst g g) hSm1 hQC1
  have hsnc2 : InStrictNormalCrossingPosition (pullback.snd g g ≫ S.objSpec) [H.comap (pullback.fst g g)] := by
    rw [hstruct]
    exact hsnc1
  have hs1 := isStrictPullbackBlowupSeq_reduceAlongHypersurface_pullback hstar hinImpl hmcImpl hsap hinv P hmono A B hspec T hPdimT
    S hSV hSO hSdim H hH hHsnc (pullback.fst g g) hSm1 hFl1 hSu1 hEt1
    (H.comap (pullback.fst g g)) hadm1 hsnc1
  have hs2Impl := isStrictPullbackBlowupSeq_reduceAlongHypersurface_pullback hstar hinImpl hmcImpl hsap hinv P hmono A B hspec T hPdimT
    S hSV hSO hSdim H hH hHsnc (pullback.snd g g) hSm2 hFl2 hSu2 hEt2
    (H.comap (pullback.fst g g)) hadm2 hsnc2
  have hseq : (MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S')
        (LowerDimReductionPullback.pullbackTriple S (pullback.snd g g))
        (H.comap (pullback.fst g g))).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      = (MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S')
        (LowerDimReductionPullback.pullbackTriple S (pullback.fst g g))
        (H.comap (pullback.fst g g))).toMarkedSequenceOfBlowups.toSequenceOfBlowups :=
    eq_of_heq (heq_reduceAlongHypersurface_of_eq hinv T (fun S' _ i => A i S') htriple
      (H.comap (pullback.fst g g)) (H.comap (pullback.fst g g))
      (HEq.refl (H.comap (pullback.fst g g))))
  have hs2' : IsStrictPullbackBlowupSeq (pullback.snd g g)
      (MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S')
        (LowerDimReductionPullback.pullbackTriple S (pullback.fst g g))
        (H.comap (pullback.fst g g))).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S') S H).toMarkedSequenceOfBlowups.toSequenceOfBlowups := by
    rw [← hseq]
    exact hs2Impl
  have hbc1 : IsStrictPullbackBlowupSeq (pullback.fst g g)
      ((MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S')
          S H).toMarkedSequenceOfBlowups.toSequenceOfBlowups.baseChangeImpl_2 (pullback.fst g g))
      (MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S') S H).toMarkedSequenceOfBlowups.toSequenceOfBlowups :=
    isStrictPullbackSequenceOfBlowups_baseChange _ _
  have hbc2 : IsStrictPullbackBlowupSeq (pullback.snd g g)
      ((MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S')
          S H).toMarkedSequenceOfBlowups.toSequenceOfBlowups.baseChangeImpl_2 (pullback.snd g g))
      (MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S') S H).toMarkedSequenceOfBlowups.toSequenceOfBlowups :=
    isStrictPullbackSequenceOfBlowups_baseChange _ _
  have e1 := hbc1.isomorphicImpl hs1
  have e2 := hbc2.isomorphicImpl hs2'
  obtain ⟨s, hs⟩ := exists_isStrictPullback_of_isomorphic_baseChange g
    (MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S') S H).toMarkedSequenceOfBlowups.toSequenceOfBlowups
    (e1.trans e2.symm)
  exact ⟨BlowupSequenceData.ofSequenceOfBlowups s, hs.of_isomorphic_base (BlowupSequenceData.ofSequenceOfBlowups_toSequenceOfBlowups_isomorphic s).symm⟩

theorem exists_isStrictPullback_coverMarkedSequence
    (hstar : MaxContactCoverProperties.{u}) (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u}) (hinv : ComapIsoInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u})
    (hspec : ∀ j : ℕ, IsBoundaryDivisorReduction P j (A j) B)
    (hmcImpl : BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned.{u})
    (hsap : BoundarySeparationBaseChange.MaxContactHypersurfaceSmoothPullback.{u})
    (T : MarkedIdealWithBoundary.{u}) (h : MaxContactFunctoriality.OrderReductionHypotheses P T) :
    ∃ d : BlowupSequenceData T.scheme,
      IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl T h.valid)
        (MaxContactCoverData.coverMarkedBlowupData T h.valid hinv (MaxContactFunctoriality.lowerDimensionalFamily A T)).toSequenceOfBlowupsAux
        d.toSequenceOfBlowupsAux := by
  classical
  obtain ⟨d, hd⟩ :=
    exists_isStrictPullbackBlowupSeq_reduceAlongHypersurface hstar hinImpl hmcImpl hsap hinv P hmono A B hspec
      T h.dim_prop
      (MaxContactCoverData.coverTriple T h.valid) (BoundarySeparationByMaxContact.isAdmissible_coverTriple hstar P T h)
      (BoundarySeparationByMaxContact.orderAt_coverTriple_ideal_le_mult hstar P T h)
      (hstar.krullDimSuccLeDim T h.valid)
      (MaxContactCoverData.coverMapImpl T h.valid)
      (MaxContactCoverData.etale_coverMap_of_isAdmissible T h.valid)
      (MaxContactCoverData.smooth_coverMap_of_isAdmissible T h.valid)
      (MaxContactCoverData.flat_coverMap_of_isAdmissible T h.valid)
      (MaxContactCoverData.surjective_coverMap T h.valid (hstar.exists_goodCover T h.valid h.orderLE))
      T.objSpec rfl
      (MaxContactCoverData.schemeIdealSheafData T h.valid) rfl
      T.boundary rfl
      (MaxContactCoverData.coverMaxContactIdeal T h.valid)
      (by
        intro _inst
        exact BoundarySeparationByMaxContact.isMaxContactHypersurface_coverMaxContactIdeal hstar P T h)
      (BoundarySeparationByMaxContact.inStrictNormalCrossingPosition_coverMaxContactIdeal hstar P T h)
  have hcs : MaxContactCoverData.coverMarkedBlowupData T h.valid hinv (MaxContactFunctoriality.lowerDimensionalFamily A T)
      = MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S')
          (MaxContactCoverData.coverTriple T h.valid)
          (MaxContactCoverData.coverMaxContactIdeal T h.valid) := by
    with_unfolding_all rfl
  refine ⟨d, ?_⟩
  rw [hcs, ← MarkedBlowupSequenceData.toMarkedSequence_toSequenceOfBlowups]
  exact hd

end MaxContactCoverDescent

end FunctorialResolution

end
