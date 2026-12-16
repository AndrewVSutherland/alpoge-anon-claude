import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossingsSmoothBaseChange
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatDescent
import R.BlowupsOfSchemes.BlowupSequences.IsoBlowupRemovalBaseChange
import R.BlowupsOfSchemes.BlowupSequences.IsoBlowupRemoval
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceIsomorphism
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.ResolutionOfSingularities.OrderReduction.IsMaxContactHypersurface
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.OrderReduction.TunedSheafBasic
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.BoundaryRelabeling
import R.ResolutionOfSingularities.OrderReduction.LowerDimReductionSmoothPullback
import R.ResolutionOfSingularities.OrderReduction.MaxContactGeometryHypotheses
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.BoundarySeparation
import R.ResolutionOfSingularities.OrderReduction.MaxContactResolution
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.OrderReduction.IteratedStrictTransformPullback
import R.ResolutionOfSingularities.OrderReduction.FaithfullyFlatDescent
import R.ResolutionOfSingularities.OrderReduction.MaxContactCover
import R.ResolutionOfSingularities.OrderReduction.MaxContactCoverProperties
import R.ResolutionOfSingularities.OrderReduction.BoundarySeparationBaseChange
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

theorem isPullback_of_length_eq_zero_of_length_eq_zero {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (t : SequenceOfBlowups X') (s : SequenceOfBlowups X) (ht : t.length = 0) (hs : s.length = 0) :
    IsPullbackBlowupSequence φ t s := by
  refine isPullback_of_length_zero_of_comap_center_eq_top φ t s ht ?_
  intro i hi _ _
  exact absurd hi (by omega)

namespace MaxContactFunctoriality

def removeUnitIdeals {X : Scheme.{u}} (L : List X.IdealSheafData) : List X.IdealSheafData :=
  L.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem removeUnitIdeals_cons_top {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    removeUnitIdeals ((⊤ : X.IdealSheafData) :: L) = removeUnitIdeals L := by
  simp [removeUnitIdeals]

private theorem removeUnitIdeals_cons_of_ne_top {X : Scheme.{u}} {D : X.IdealSheafData}
    (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    removeUnitIdeals (D :: L) = D :: removeUnitIdeals L := by
  simp [removeUnitIdeals, hD]

theorem removeUnitIdeals_map_comap_removeUnitIdeals {X Y : Scheme.{u}} (f : Y ⟶ X) (L : List X.IdealSheafData) :
    removeUnitIdeals (List.map (fun D => D.comap f) (removeUnitIdeals L)) =
      removeUnitIdeals (List.map (fun D => D.comap f) L) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      rw [removeUnitIdeals_cons_top, ih]
      simp only [List.map_cons, Scheme.IdealSheafData.comap_top]
      rw [removeUnitIdeals_cons_top]
    · rw [removeUnitIdeals_cons_of_ne_top hD]
      simp only [List.map_cons]
      by_cases hD' : D.comap f = ⊤
      · rw [hD', removeUnitIdeals_cons_top, removeUnitIdeals_cons_top, ih]
      · rw [removeUnitIdeals_cons_of_ne_top hD', removeUnitIdeals_cons_of_ne_top hD', ih]

noncomputable abbrev smoothPullbackTriple (S : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    MarkedIdealWithBoundary.{u} :=
  (S.pullbackAlong X' (q ≫ S.objSpec) q).withBoundary
    (removeUnitIdeals (S.pullbackAlong X' (q ≫ S.objSpec) q).boundary)

def RootMaxContactCoverProperties (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → PrincipalizationAssignment.{u}) : Prop :=
  ∀ (rootMaxContactCoverProperties : _root_.FunctorialResolution.MaxContactCoverProperties.{u}) (rootOrderReduction : OrderReduction.OrderReductionHypotheses_2.{u})
    (hstar_2 : BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned.{u})
    (rootBoundarySeparationBaseChange : BoundarySeparationBaseChange.MaxContactHypersurfaceSmoothPullback.{u}),
    (∀ a b : ℕ, a ≤ b → P b → P a) →
    ∀ B : PrincipalizationAssignment.{u}, (∀ j : ℕ, IsBoundaryDivisorReduction P j (A j) B) →
      IsBoundaryPositionInvariant P A →
      ∀ T T' : MarkedIdealWithBoundary.{u}, P T.dim → P T'.dim →
        ∀ S : MarkedIdealWithBoundary.{u}, S.IsAdmissibleImpl →
          (∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) →
          S.dim ≤ T.dim →
          ∀ H : S.scheme.IdealSheafData,
            (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.objSpec],
                IsMaxContactHypersurface S.base S.objSpec S.ideal S.mult H) →
            InStrictNormalCrossingPosition S.objSpec [H] →
            (∀ D ∈ S.boundary, D ≠ ⊤) →
            ∀ {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q],
              (smoothPullbackTriple S q).IsAdmissibleImpl →
              (smoothPullbackTriple S q).dim ≤ T'.dim →
              (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType (smoothPullbackTriple S q).objSpec],
                  IsMaxContactHypersurface (smoothPullbackTriple S q).base
                    (smoothPullbackTriple S q).objSpec (smoothPullbackTriple S q).ideal
                    (smoothPullbackTriple S q).mult (H.comap q)) →
              InStrictNormalCrossingPosition (smoothPullbackTriple S q).objSpec [H.comap q] →
              IsPullbackBlowupSequence q
                (MaxContactReduction.reduceAlongHypersurface hinv T' (lowerDimensionalFamily A T') (smoothPullbackTriple S q)
                  (H.comap q)).toMarkedSequenceOfBlowups.toSequenceOfBlowups
                (MaxContactReduction.reduceAlongHypersurface hinv T (lowerDimensionalFamily A T) S H).toMarkedSequenceOfBlowups.toSequenceOfBlowups

def TrivialOnEmptyOrderLocus (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → PrincipalizationAssignment.{u}) : Prop :=
  ∀ T : MarkedIdealWithBoundary.{u}, OrderReductionHypotheses P T →
    ∀ {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] (t : SequenceOfBlowups Y),
      t.length = 0 →
      orderAtLeastLocus (T.ideal.comap g) T.mult = (∅ : Set ↥Y) →
      IsPullbackBlowupSequence g t (maxContactPrincipalization hinv A T).toSequenceOfBlowups

noncomputable abbrev dropTrivialBoundaryPullback (T : MarkedIdealWithBoundary.{u}) {Y : Scheme.{u}}
    (qYImpl : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : MarkedIdealWithBoundary.{u} :=
  ((MaxContactReduction.dropTrivialBoundary T).pullbackAlong Y qYImpl h).withBoundary (removeUnitIdeals E')

theorem reduceAlongHypersurface_isomorphic_of_isMaxContactHypersurface
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u})
    (hspec : ∀ j : ℕ, IsBoundaryDivisorReduction P j (A j) B)
    (isBoundaryPositionInvariant_2 : IsBoundaryPositionInvariant P A)
    (hstar0 : _root_.FunctorialResolution.MaxContactCoverProperties.{u}) (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u})
    (hMC : BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned.{u})
    (hAdm : BoundarySeparationBaseChange.MaxContactHypersurfaceSmoothPullback.{u})
    (T : MarkedIdealWithBoundary.{u}) (hP : P T.dim)
    (S : MarkedIdealWithBoundary.{u}) (hvImpl : S.IsAdmissibleImpl)
    (hordImpl : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hdim : S.dim ≤ T.dim)
    (H H' : S.scheme.IdealSheafData)
    (hH : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.objSpec],
      IsMaxContactHypersurface S.base S.objSpec S.ideal S.mult H)
    (hHsnc : InStrictNormalCrossingPosition S.objSpec [H])
    (hHImpl : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.objSpec],
      IsMaxContactHypersurface S.base S.objSpec S.ideal S.mult H')
    (inStrictNormalCrossingPositionBase : InStrictNormalCrossingPosition S.objSpec [H']) :
    (MaxContactReduction.reduceAlongHypersurface hinv T (lowerDimensionalFamily A T) S H).toMarkedSequenceOfBlowups.toSequenceOfBlowups.IsomorphicImpl_2
      (MaxContactReduction.reduceAlongHypersurface hinv T (lowerDimensionalFamily A T) S H').toMarkedSequenceOfBlowups.toSequenceOfBlowups := by
  have hsmid : AlgebraicGeometry.Smooth (𝟙 S.scheme) := inferInstance
  have hflid : AlgebraicGeometry.Flat (𝟙 S.scheme) := inferInstance
  have hsuid : AlgebraicGeometry.Surjective (𝟙 S.scheme) := inferInstance
  have hft2Impl : AlgebraicGeometry.LocallyOfFiniteType S.objSpec := hvImpl.locallyOfFiniteType
  have hpb : LowerDimReductionPullback.pullbackTriple S (𝟙 S.scheme) = S := by
    simp [LowerDimReductionPullback.pullbackTriple, MarkedIdealWithBoundary.pullbackAlong]
  have hVpb : (LowerDimReductionPullback.pullbackTriple S (𝟙 S.scheme)).IsAdmissibleImpl := by rw [hpb]; exact hvImpl
  have hdimpb : (LowerDimReductionPullback.pullbackTriple S (𝟙 S.scheme)).dim ≤ T.dim := by rw [hpb]; exact hdim
  have hHup : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (LowerDimReductionPullback.pullbackTriple S (𝟙 S.scheme)).objSpec],
      IsMaxContactHypersurface (LowerDimReductionPullback.pullbackTriple S (𝟙 S.scheme)).base
        (LowerDimReductionPullback.pullbackTriple S (𝟙 S.scheme)).objSpec
        (LowerDimReductionPullback.pullbackTriple S (𝟙 S.scheme)).ideal
        (LowerDimReductionPullback.pullbackTriple S (𝟙 S.scheme)).mult H := by
    intro inst
    exact isMaxContactHypersurface_of_triple_eq hpb inst hft2Impl H H HEq.rfl (@hH hft2Impl)
  have hHupsnc : InStrictNormalCrossingPosition (LowerDimReductionPullback.pullbackTriple S (𝟙 S.scheme)).objSpec [H] :=
    inStrictNormalCrossingPosition_of_triple_eq hpb [H] [H] HEq.rfl hHsnc
  have hA := BoundarySeparationBaseChange.isStrictPullbackBlowupSeq_reduceAlongHypersurface hstar0 hinImpl hMC hAdm hinv P hmono A B hspec
    T hP S hvImpl hordImpl hdim H hH hHsnc (𝟙 S.scheme) hVpb hdimpb H hHup hHupsnc
  have hB := BoundarySeparationBaseChange.isStrictPullbackBlowupSeq_reduceAlongHypersurface hstar0 hinImpl hMC hAdm hinv P hmono A B hspec
    T hP S hvImpl hordImpl hdim H' hHImpl inStrictNormalCrossingPositionBase (𝟙 S.scheme) hVpb hdimpb H hHup hHupsnc
  exact hA.sizeBound hB (SequenceOfBlowups.isomorphic_refl _)

private theorem map_comap_map_comap {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap f) (List.map (fun D => D.comap g) L)
      = List.map (fun D => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  exact List.map_congr_left (fun D _ => (Scheme.IdealSheafData.comap_comp D f g).symm)

private theorem dropTrivialBoundary_boundary_eq_removeUnitIdeals (T : MarkedIdealWithBoundary.{u}) :
    (MaxContactReduction.dropTrivialBoundary T).boundary = removeUnitIdeals T.boundary := by
  rw [MaxContactReduction.dropTrivialBoundary_boundary]
  exact List.filter_congr (fun D _ => congrArg _ (Subsingleton.elim _ _))

private theorem removeUnitIdeals_eq_of_sameNontrivialBoundary {X : Scheme.{u}} {L L' : List X.IdealSheafData}
    (hL : MarkedIdealWithBoundary.SameNontrivialBoundary L L') : removeUnitIdeals L = removeUnitIdeals L' := by
  have hdn : ∀ D : X.IdealSheafData,
      (@decide (D ≠ ⊤) (Classical.propDecidable _))
        = !(@decide (D = ⊤) (Classical.propDecidable _)) :=
    fun D => @decide_not (D = ⊤) (Classical.propDecidable _) (Classical.propDecidable _)
  have hL' : List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L
      = List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L' := hL
  have h1 : removeUnitIdeals L = List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L :=
    List.filter_congr (fun D _ => hdn D)
  have h2 : List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L' = removeUnitIdeals L' :=
    List.filter_congr (fun D _ => (hdn D).symm)
  exact h1.trans (hL'.trans h2)

private theorem removeUnitIdeals_map_comap_congr {X Y : Scheme.{u}} (g : X ⟶ Y)
    {L L' : List Y.IdealSheafData}
    (hL : removeUnitIdeals L = removeUnitIdeals L') :
    removeUnitIdeals (List.map (fun D => D.comap g) L)
      = removeUnitIdeals (List.map (fun D => D.comap g) L') := by
  rw [← removeUnitIdeals_map_comap_removeUnitIdeals g L, ← removeUnitIdeals_map_comap_removeUnitIdeals g L', hL]

private theorem markedIdealWithBoundary_mk_congr {k : Type u} [fkImpl : Field k] {Z : Scheme.{u}}
    {p₁ p₂ : Z ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : Z.IdealSheafData} {m₁ m₂ : ℕ}
    {b₁ b₂ : List Z.IdealSheafData}
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hb : b₁ = b₂) :
    ({ base := k, instField := fkImpl, scheme := Z, objSpec := p₁, ideal := I₁, mult := m₁,
        boundary := b₁ } : MarkedIdealWithBoundary.{u}) =
      { base := k, instField := fkImpl, scheme := Z, objSpec := p₂, ideal := I₂, mult := m₂,
        boundary := b₂ } := by
  subst hp; subst hI; subst hm; subst hb; rfl

theorem smoothPullbackTriple_coverTriple_eq (T : MarkedIdealWithBoundary.{u}) {Y : Scheme.{u}}
    (qYImpl : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.objSpec = qYImpl)
    (E' : List Y.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y qYImpl h).boundary E')
    (htrimv : (MaxContactReduction.dropTrivialBoundary T).IsAdmissibleImpl)
    (hpbv : (dropTrivialBoundaryPullback T qYImpl h E').IsAdmissibleImpl)
    [AlgebraicGeometry.Surjective (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T qYImpl h E') hpbv)]
    [AlgebraicGeometry.Surjective
      (Limits.pullback.fst (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T qYImpl h E') hpbv ≫ h)
        (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv))] :
    smoothPullbackTriple (MaxContactCoverData.coverTriple (dropTrivialBoundaryPullback T qYImpl h E') hpbv)
        (Limits.pullback.fst
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T qYImpl h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)) =
      smoothPullbackTriple (MaxContactCoverData.coverTriple (MaxContactReduction.dropTrivialBoundary T) htrimv)
        (Limits.pullback.snd
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T qYImpl h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)) := by
  subst hq
  have hcondImpl :
      Limits.pullback.fst
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
        (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
      = Limits.pullback.snd
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
        MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv := Limits.pullback.condition
  have hcond2 :
      (Limits.pullback.fst
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
        MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv) ≫ h
      = Limits.pullback.snd
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
        MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv :=
    (Category.assoc _ _ _).trans hcondImpl
  have hti : MaxContactCoverData.schemeIdealSheafData (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv
      = (MaxContactCoverData.schemeIdealSheafData (MaxContactReduction.dropTrivialBoundary T) htrimv).comap h := by
    have : AlgebraicGeometry.Smooth T.objSpec := htrimv.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType T.objSpec := htrimv.locallyOfFiniteType
    have : AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.objSpec) := hpbv.locallyOfFiniteType
    exact balancedTunedSheaf_comap T.base T.objSpec h T.ideal T.mult
  have hsmC := congrArg (fun φ => φ ≫ T.objSpec) hcond2
  have hsmImpl :
      Limits.pullback.fst
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
        (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫
          (h ≫ T.objSpec))
      = Limits.pullback.snd
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
        (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv ≫ T.objSpec) :=
    (Category.assoc _ _ _).symm.trans
      ((Category.assoc _ _ _).symm.trans (hsmC.trans (Category.assoc _ _ _)))
  have i1Impl := congrArg (fun J => (J.comap
      (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv)).comap
      (Limits.pullback.fst
        (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
        (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv))) hti
  have i2Impl :
      (((MaxContactCoverData.schemeIdealSheafData (MaxContactReduction.dropTrivialBoundary T) htrimv).comap h).comap
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv)).comap
        (Limits.pullback.fst
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv))
      = (MaxContactCoverData.schemeIdealSheafData (MaxContactReduction.dropTrivialBoundary T) htrimv).comap
        (Limits.pullback.fst
            (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
            (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)) :=
    (congrArg (fun J => J.comap
        (Limits.pullback.fst
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)))
      (Scheme.IdealSheafData.comap_comp
        (MaxContactCoverData.schemeIdealSheafData (MaxContactReduction.dropTrivialBoundary T) htrimv)
        (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv)
        h).symm).trans
      (Scheme.IdealSheafData.comap_comp
        (MaxContactCoverData.schemeIdealSheafData (MaxContactReduction.dropTrivialBoundary T) htrimv) _ _).symm
  have i3Impl := congrArg
      (fun φ => (MaxContactCoverData.schemeIdealSheafData (MaxContactReduction.dropTrivialBoundary T) htrimv).comap φ) hcondImpl
  have i4Impl :
      (MaxContactCoverData.schemeIdealSheafData (MaxContactReduction.dropTrivialBoundary T) htrimv).comap
          (Limits.pullback.snd
              (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
              (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
            MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)
      = ((MaxContactCoverData.schemeIdealSheafData (MaxContactReduction.dropTrivialBoundary T) htrimv).comap
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)).comap
        (Limits.pullback.snd
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)) :=
    Scheme.IdealSheafData.comap_comp
      (MaxContactCoverData.schemeIdealSheafData (MaxContactReduction.dropTrivialBoundary T) htrimv) _ _
  have hideal_2 :
      ((MaxContactCoverData.schemeIdealSheafData (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv).comap
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv)).comap
        (Limits.pullback.fst
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv))
      = ((MaxContactCoverData.schemeIdealSheafData (MaxContactReduction.dropTrivialBoundary T) htrimv).comap
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)).comap
        (Limits.pullback.snd
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)) :=
    i1Impl.trans (i2Impl.trans (i3Impl.trans i4Impl))
  have hE'' : removeUnitIdeals E' = removeUnitIdeals (List.map (fun D => D.comap h) T.boundary) :=
    (removeUnitIdeals_eq_of_sameNontrivialBoundary hE).symm
  have b1Impl :
      List.map (fun D => D.comap
          (Limits.pullback.fst
            (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
            (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)))
        (List.map (fun D => D.comap
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv))
          (removeUnitIdeals E'))
      = List.map (fun D => D.comap
          (Limits.pullback.fst
              (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
              (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
            MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv))
          (removeUnitIdeals E') := map_comap_map_comap _ _ _
  have hb :
      removeUnitIdeals (List.map (fun D => D.comap
          (Limits.pullback.fst
            (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
            (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)))
        (List.map (fun D => D.comap
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv))
          (removeUnitIdeals E')))
      = removeUnitIdeals (List.map (fun D => D.comap
          (Limits.pullback.snd
            (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
            (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)))
        (List.map (fun D => D.comap
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv))
          (MaxContactReduction.dropTrivialBoundary T).boundary)) :=
    calc removeUnitIdeals (List.map (fun D => D.comap
          (Limits.pullback.fst
            (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
            (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)))
        (List.map (fun D => D.comap
          (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv))
          (removeUnitIdeals E')))
        = removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.fst
                (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv))
            (removeUnitIdeals E')) := congrArg removeUnitIdeals b1Impl
      _ = removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.fst
                (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv))
            E') := removeUnitIdeals_map_comap_removeUnitIdeals _ _
      _ = removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.fst
                (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv))
            (List.map (fun D => D.comap h) T.boundary)) := removeUnitIdeals_map_comap_congr _ hE''
      _ = removeUnitIdeals (List.map (fun D => D.comap
            ((Limits.pullback.fst
                (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv) ≫ h))
            T.boundary) := congrArg removeUnitIdeals (map_comap_map_comap _ h _)
      _ = removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.snd
                (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv))
            T.boundary) :=
          congrArg (fun φ => removeUnitIdeals (List.map (fun D => D.comap φ) T.boundary)) hcond2
      _ = removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.snd
                (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv))
            (removeUnitIdeals T.boundary)) := (removeUnitIdeals_map_comap_removeUnitIdeals _ _).symm
      _ = removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.snd
                (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv))
            (MaxContactReduction.dropTrivialBoundary T).boundary) :=
          congrArg (fun L => removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.snd
                (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)) L))
            (dropTrivialBoundary_boundary_eq_removeUnitIdeals T).symm
      _ = removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.snd
              (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T (h ≫ T.objSpec) h E') hpbv ≫ h)
              (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)))
          (List.map (fun D => D.comap
            (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv))
            (MaxContactReduction.dropTrivialBoundary T).boundary)) :=
          congrArg removeUnitIdeals (map_comap_map_comap _ _ _).symm
  exact markedIdealWithBoundary_mk_congr hsmImpl hideal_2 rfl hb

private theorem filter_eq_removeUnitIdeals {X : Scheme.{u}}
    (p : X.IdealSheafData → Bool) (hp : ∀ D : X.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (L : List X.IdealSheafData) : L.filter p = removeUnitIdeals L := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      have hpf : p (⊤ : X.IdealSheafData) = false := by
        cases hb : p (⊤ : X.IdealSheafData) with
        | false => rfl
        | true => exact absurd ((hp ⊤).1 hb) (fun hNeInProof => hNeInProof rfl)
      rw [removeUnitIdeals_cons_top]
      simp [hpf, ih]
    · have hptImpl : p D = true := (hp D).2 hD
      rw [removeUnitIdeals_cons_of_ne_top hD]
      simp [hptImpl, ih]

private theorem dropTrivialBoundary_eq_withBoundary_removeUnitIdeals (S : MarkedIdealWithBoundary.{u}) :
    MaxContactReduction.dropTrivialBoundary S = S.withBoundary (removeUnitIdeals S.boundary) := by
  rw [MaxContactReduction.dropTrivialBoundary_def]
  exact congrArg S.withBoundary
    (filter_eq_removeUnitIdeals _ (fun D => by simp) S.boundary)

private theorem ne_top_of_mem_removeUnitIdeals {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ∀ D ∈ removeUnitIdeals L, D ≠ ⊤ := by
  induction L with
  | nil =>
    intro D hD
    simp [removeUnitIdeals] at hD
  | cons C L ih =>
    intro D hD
    by_cases hC : C = ⊤
    · subst hC
      rw [removeUnitIdeals_cons_top] at hD
      exact ih D hD
    · rw [removeUnitIdeals_cons_of_ne_top hC] at hD
      rcases List.mem_cons.1 hD with h1 | h1
      · subst h1; exact hC
      · exact ih D h1

private theorem isStrictPullback_coverMarkedSequence_of_eq_of_heq (hinv : ComapIsoInvariance.{u})
    (A : ℕ → PrincipalizationAssignment.{u}) {S₁ S₂ : MarkedIdealWithBoundary.{u}} (hS : S₁ = S₂)
    (hv₁ : S₁.IsAdmissibleImpl) (hv₂ : S₂.IsAdmissibleImpl) (e₁ : BlowupSequenceData S₁.scheme) (e₂ : BlowupSequenceData S₂.scheme)
    (hee : HEq e₁ e₂)
    (hd : IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl S₁ hv₁)
        (MaxContactCoverData.coverMarkedBlowupData S₁ hv₁ hinv (lowerDimensionalFamily A S₁)).toSequenceOfBlowupsAux e₁.toSequenceOfBlowupsAux) :
    IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl S₂ hv₂)
        (MaxContactCoverData.coverMarkedBlowupData S₂ hv₂ hinv (lowerDimensionalFamily A S₂)).toSequenceOfBlowupsAux e₂.toSequenceOfBlowupsAux := by
  subst hS
  cases hee
  exact hd

private theorem orderReductionHypotheses_of_eq {P : ℕ → Prop} {S₁ S₂ : MarkedIdealWithBoundary.{u}}
    (hS : S₁ = S₂) (hy : OrderReductionHypotheses P S₁) : OrderReductionHypotheses P S₂ := by
  subst hS
  exact hy

private theorem isPullback_of_faithfullyFlat_covers {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Flat h] {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    (hf₁ : AlgebraicGeometry.Flat c₁) (hs₁ : AlgebraicGeometry.Surjective c₁)
    (hf₂ : AlgebraicGeometry.Flat c₂) (hs₂ : AlgebraicGeometry.Surjective c₂)
    (t₁ : SequenceOfBlowups C₁) (t₂ : SequenceOfBlowups C₂) (s₁ : SequenceOfBlowups X) (s₂ : SequenceOfBlowups Y)
    (hd₁ : IsStrictPullbackBlowupSeq c₁ t₁ s₁) (hd₂ : IsStrictPullbackBlowupSeq c₂ t₂ s₂)
    (hCenterNeTop : ∀ i, i < t₂.length → t₂.center i ≠ ⊤)
    (hcomp : ∀ v v' : SequenceOfBlowups (Limits.pullback (c₂ ≫ h) c₁),
      IsStrictPullbackBlowupSeq (Limits.pullback.fst (c₂ ≫ h) c₁) v t₂ →
      IsStrictPullbackBlowupSeq (Limits.pullback.snd (c₂ ≫ h) c₁) v' t₁ →
      v.withoutIsoBlowups.IsomorphicImpl_2 v'.withoutIsoBlowups) :
    IsPullbackBlowupSequence h s₂ s₁ := by
  have := hf₁
  have := hs₁
  have := hf₂
  have := hs₂
  have hfc : AlgebraicGeometry.Flat (c₂ ≫ h) :=
    CategoryTheory.MorphismProperty.comp_mem _ c₂ h inferInstance inferInstance
  have hflfst : AlgebraicGeometry.Flat (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have hsufst : AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have hw : IsStrictPullbackBlowupSeq h (s₁.baseChangeImpl_2 h) s₁ :=
    isStrictPullbackSequenceOfBlowups_baseChange s₁ h
  refine (IsStrictPullbackBlowupSeq.isPullbackSequenceOfBlowups_withoutIsoBlowups hw).of_isomorphic ?_
  have hu : IsStrictPullbackBlowupSeq (c₂ ≫ h) (s₁.baseChangeImpl_2 (c₂ ≫ h)) s₁ :=
    isStrictPullbackSequenceOfBlowups_baseChange s₁ (c₂ ≫ h)
  have hu' : IsStrictPullbackBlowupSeq c₂ (s₁.baseChangeImpl_2 (c₂ ≫ h)) (s₁.baseChangeImpl_2 h) :=
    hu.baseChange_of_comp
  have hvImpl : IsStrictPullbackBlowupSeq (Limits.pullback.fst (c₂ ≫ h) c₁)
      ((s₁.baseChangeImpl_2 (c₂ ≫ h)).baseChangeImpl_2 (Limits.pullback.fst (c₂ ≫ h) c₁))
      (s₁.baseChangeImpl_2 (c₂ ≫ h)) := isStrictPullbackSequenceOfBlowups_baseChange _ _
  have hv2Impl : IsStrictPullbackBlowupSeq (Limits.pullback.fst (c₂ ≫ h) c₁)
      (t₂.baseChangeImpl_2 (Limits.pullback.fst (c₂ ≫ h) c₁)) t₂ :=
    isStrictPullbackSequenceOfBlowups_baseChange _ _
  have hv1 : IsStrictPullbackBlowupSeq (Limits.pullback.snd (c₂ ≫ h) c₁)
      (t₁.baseChangeImpl_2 (Limits.pullback.snd (c₂ ≫ h) c₁)) t₁ :=
    isStrictPullbackSequenceOfBlowups_baseChange _ _
  have e1 : IsStrictPullbackBlowupSeq (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      ((s₁.baseChangeImpl_2 (c₂ ≫ h)).baseChangeImpl_2 (Limits.pullback.fst (c₂ ≫ h) c₁)) s₁ :=
    (hvImpl.comp hu).congr_homImpl Limits.pullback.condition
  have e2 : IsStrictPullbackBlowupSeq (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      (t₁.baseChangeImpl_2 (Limits.pullback.snd (c₂ ≫ h) c₁)) s₁ := hv1.comp hd₁
  have e3Impl : ((s₁.baseChangeImpl_2 (c₂ ≫ h)).baseChangeImpl_2
      (Limits.pullback.fst (c₂ ≫ h) c₁)).IsomorphicImpl_2
      (t₁.baseChangeImpl_2 (Limits.pullback.snd (c₂ ≫ h) c₁)) := e1.isomorphicImpl e2
  have hmid : (s₁.baseChangeImpl_2 (c₂ ≫ h)).withoutIsoBlowups.IsomorphicImpl_2 t₂.withoutIsoBlowups :=
    IsStrictPullbackBlowupSeq.sizeBound hvImpl.withoutIsoBlowups hv2Impl.withoutIsoBlowups
      ((e3Impl.withoutIsoBlowups).trans (hcomp _ _ hv2Impl hv1).symm)
  have hfin : (s₁.baseChangeImpl_2 h).withoutIsoBlowups.IsomorphicImpl_2 s₂.withoutIsoBlowups :=
    IsStrictPullbackBlowupSeq.sizeBound hu'.withoutIsoBlowups hd₂.withoutIsoBlowups hmid
  exact hfin.trans (SequenceOfBlowups.withoutIsoBlowups_isomorphic_self s₂
    (fun i hi => hd₂.center_ne_top_of_forall_center_ne_top hCenterNeTop i hi))

private theorem smooth_pullback_fst_snd_and_surjective_fst {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Smooth h]
    {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    [AlgebraicGeometry.Smooth c₁] [AlgebraicGeometry.Smooth c₂]
    [AlgebraicGeometry.Surjective c₁] :
    AlgebraicGeometry.Smooth (Limits.pullback.fst (c₂ ≫ h) c₁) ∧
      AlgebraicGeometry.Smooth (Limits.pullback.snd (c₂ ≫ h) c₁) ∧
        AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := by
  have hcc : AlgebraicGeometry.Smooth (c₂ ≫ h) := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private theorem smoothPullbackTriple_eq_dropTrivialBoundary (S : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) :
    smoothPullbackTriple S q = MaxContactReduction.dropTrivialBoundary (S.pullbackAlong X' (q ≫ S.objSpec) q) :=
  (dropTrivialBoundary_eq_withBoundary_removeUnitIdeals (S.pullbackAlong X' (q ≫ S.objSpec) q)).symm

private theorem boundary_ne_top_of_eq {S₁ S₂ : MarkedIdealWithBoundary.{u}} (hS : S₁ = S₂)
    (hb : ∀ D ∈ S₁.boundary, D ≠ ⊤) : ∀ D ∈ S₂.boundary, D ≠ ⊤ := by
  subst hS
  exact hb

private theorem coverTriple_boundary_ne_top (S : MarkedIdealWithBoundary.{u}) (hvImpl : S.IsAdmissibleImpl)
    [AlgebraicGeometry.Surjective (MaxContactCoverData.coverMapImpl S hvImpl)]
    (hb : ∀ D ∈ S.boundary, D ≠ ⊤) :
    ∀ D ∈ (MaxContactCoverData.coverTriple S hvImpl).boundary, D ≠ ⊤ := by
  refine boundary_ne_top_of_eq (MaxContactOpenCover.coverTriple_eq_tunedTriple_pullbackAlong S hvImpl).symm ?_
  intro D hD
  have hD2Impl : D ∈ List.map (fun D₀ : S.scheme.IdealSheafData =>
      D₀.comap (MaxContactCoverData.coverMapImpl S hvImpl)) S.boundary := hD
  obtain ⟨D₀, hFactorialIdentity, rfl⟩ := List.mem_map.1 hD2Impl
  exact (comap_ne_top_iff_of_surjective (MaxContactCoverData.coverMapImpl S hvImpl) D₀).2 (hb D₀ hFactorialIdentity)

private theorem orderAt_coverTriple_le_mult (hstar0 : _root_.FunctorialResolution.MaxContactCoverProperties.{u})
    (horder : CoSupportTunedSheafEqAndOrderLE.{u}) (S : MarkedIdealWithBoundary.{u}) (hvImpl : S.IsAdmissibleImpl)
    (hordImpl : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hmax : MaxOrderEq S.ideal S.mult) :
    ∀ x : ↥(MaxContactCoverData.coverTriple S hvImpl).scheme,
      orderAt (MaxContactCoverData.coverTriple S hvImpl).ideal x
        ≤ ((MaxContactCoverData.coverTriple S hvImpl).mult : ℕ∞) := by
  have hgood := MaxContactCoverData.isMaxContactCover_chosenCoverData S hvImpl (hstar0.exists_goodCover S hvImpl hordImpl)
  have hcvImpl : (MaxContactCoverData.coverTriple S hvImpl).IsAdmissibleImpl :=
    hstar0.coverTriple_valid S hvImpl hordImpl hgood
  have hsmImpl : AlgebraicGeometry.Smooth S.objSpec := hvImpl.smooth
  have hft : AlgebraicGeometry.LocallyOfFiniteType S.objSpec := hvImpl.locallyOfFiniteType
  have hcz : CharZero S.base := hvImpl.charZero
  have hnoe : IsNoetherianRing S.base := inferInstance
  have hsmc : AlgebraicGeometry.Smooth (MaxContactCoverData.coverMapImpl S hvImpl) :=
    MaxContactCoverData.smooth_coverMap_of_isAdmissible S hvImpl
  have hs : 1 ≤ MaxContactCoverData.tunedMult S := hcvImpl.one_le_mult
  have hOL : OrderLE (MaxContactCoverData.schemeIdealSheafData S hvImpl) (MaxContactCoverData.tunedMult S) :=
    horder.orderLE S.base S.scheme S.objSpec S.ideal S.mult hvImpl.one_le_mult hmax
      (MaxContactCoverData.tunedMult S) hs
  have hOL' : ∀ y : ↥S.scheme, orderAt (MaxContactCoverData.schemeIdealSheafData S hvImpl) y
      ≤ ((MaxContactCoverData.tunedMult S : ℕ) : ℕ∞) := hOL
  intro x
  show orderAt ((MaxContactCoverData.schemeIdealSheafData S hvImpl).comap (MaxContactCoverData.coverMapImpl S hvImpl)) x
      ≤ ((MaxContactCoverData.tunedMult S : ℕ) : ℕ∞)
  rw [orderAt_comap S.base S.objSpec (MaxContactCoverData.coverMapImpl S hvImpl)
    (MaxContactCoverData.schemeIdealSheafData S hvImpl) x]
  exact hOL' _

private theorem withoutIsoBlowups_isomorphic_of_smoothPullbackTriple_eq
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u})
    (hspec : ∀ j : ℕ, IsBoundaryDivisorReduction P j (A j) B)
    (hshift : IsBoundaryPositionInvariant P A)
    (hstar0 : _root_.FunctorialResolution.MaxContactCoverProperties.{u}) (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u})
    (hMC : BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned.{u})
    (hAdm : BoundarySeparationBaseChange.MaxContactHypersurfaceSmoothPullback.{u})
    (hdel : RootMaxContactCoverProperties hinv P A) (htv : DropTrivialBoundaryAdmissible.{u})
    (S₁ S₂ : MarkedIdealWithBoundary.{u}) (hv₁ : S₁.IsAdmissibleImpl) (hv₂ : S₂.IsAdmissibleImpl)
    (hP₁ : P S₁.dim) (hP₂ : P S₂.dim)
    (hOrderAtLeMult_3 : ∀ x : ↥S₁.scheme, orderAt S₁.ideal x ≤ (S₁.mult : ℕ∞))
    (hOrderAtLeMult_4 : ∀ x : ↥S₂.scheme, orderAt S₂.ideal x ≤ (S₂.mult : ℕ∞))
    (orderAtLeastLocusIdeal_3 : (orderAtLeastLocus S₁.ideal S₁.mult).Nonempty)
    (orderAtLeastLocusIdeal_2 : (orderAtLeastLocus S₂.ideal S₂.mult).Nonempty)
    (hDNeTop : ∀ D ∈ S₁.boundary, D ≠ ⊤) (hDNeTop_3 : ∀ D ∈ S₂.boundary, D ≠ ⊤)
    (algebraicGeometrySurjective_2 : AlgebraicGeometry.Surjective (MaxContactCoverData.coverMapImpl S₁ hv₁))
    (algebraicGeometrySurjective_3 : AlgebraicGeometry.Surjective (MaxContactCoverData.coverMapImpl S₂ hv₂))
    (maxContactCoverDataCoverTriple_2 : ∀ x : ↥(MaxContactCoverData.coverTriple S₁ hv₁).scheme,
      orderAt (MaxContactCoverData.coverTriple S₁ hv₁).ideal x
        ≤ ((MaxContactCoverData.coverTriple S₁ hv₁).mult : ℕ∞))
    (maxContactCoverDataCoverTriple : ∀ x : ↥(MaxContactCoverData.coverTriple S₂ hv₂).scheme,
      orderAt (MaxContactCoverData.coverTriple S₂ hv₂).ideal x
        ≤ ((MaxContactCoverData.coverTriple S₂ hv₂).mult : ℕ∞))
    {Q : Scheme.{u}}
    (π₁ : Q ⟶ (MaxContactCoverData.coverTriple S₁ hv₁).scheme)
    (π₂ : Q ⟶ (MaxContactCoverData.coverTriple S₂ hv₂).scheme)
    (algebraicGeometrySmooth_26 : AlgebraicGeometry.Smooth π₁) (algebraicGeometrySmooth_27 : AlgebraicGeometry.Smooth π₂)
    (hdeleq : smoothPullbackTriple (MaxContactCoverData.coverTriple S₂ hv₂) π₂
      = smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁)
    (hqc : AlgebraicGeometry.QuasiCompact
      (π₁ ≫ (MaxContactCoverData.coverTriple S₁ hv₁).objSpec))
    (hdim : (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).dim ≤ S₂.dim)
    (v v' : SequenceOfBlowups Q)
    (hvv : IsStrictPullbackBlowupSeq π₂ v
      (MaxContactCoverData.coverMarkedBlowupData S₂ hv₂ hinv (lowerDimensionalFamily A S₂)).toSequenceOfBlowupsAux)
    (hvv' : IsStrictPullbackBlowupSeq π₁ v'
      (MaxContactCoverData.coverMarkedBlowupData S₁ hv₁ hinv (lowerDimensionalFamily A S₁)).toSequenceOfBlowupsAux) :
    v.withoutIsoBlowups.IsomorphicImpl_2 v'.withoutIsoBlowups := by
  have := hqc
  have := algebraicGeometrySurjective_2
  have := algebraicGeometrySurjective_3
  have := algebraicGeometrySmooth_26
  have := algebraicGeometrySmooth_27
  have hMaxContactCoverDataIdentity := MaxContactCoverData.isMaxContactCover_chosenCoverData S₁ hv₁ (hstar0.exists_goodCover S₁ hv₁ hOrderAtLeMult_3)
  have hMaxContactCoverDataIdentity_3 := MaxContactCoverData.isMaxContactCover_chosenCoverData S₂ hv₂ (hstar0.exists_goodCover S₂ hv₂ hOrderAtLeMult_4)
  have hMaxContactCoverDataIdentity_5 : (MaxContactCoverData.coverTriple S₁ hv₁).IsAdmissibleImpl :=
    hstar0.coverTriple_valid S₁ hv₁ hOrderAtLeMult_3 hMaxContactCoverDataIdentity
  have hMaxContactCoverDataIdentity_2 : (MaxContactCoverData.coverTriple S₂ hv₂).IsAdmissibleImpl :=
    hstar0.coverTriple_valid S₂ hv₂ hOrderAtLeMult_4 hMaxContactCoverDataIdentity_3
  have : AlgebraicGeometry.Smooth (MaxContactCoverData.coverTriple S₁ hv₁).objSpec := hMaxContactCoverDataIdentity_5.smooth
  have : AlgebraicGeometry.Smooth (MaxContactCoverData.coverTriple S₂ hv₂).objSpec := hMaxContactCoverDataIdentity_2.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactCoverData.coverTriple S₁ hv₁).objSpec := hMaxContactCoverDataIdentity_5.locallyOfFiniteType
  have : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactCoverData.coverTriple S₂ hv₂).objSpec := hMaxContactCoverDataIdentity_2.locallyOfFiniteType
  have : CharZero (MaxContactCoverData.coverTriple S₁ hv₁).base := hMaxContactCoverDataIdentity_5.charZero
  have : CharZero (MaxContactCoverData.coverTriple S₂ hv₂).base := hMaxContactCoverDataIdentity_2.charZero
  have hm₁ : 1 ≤ (MaxContactCoverData.coverTriple S₁ hv₁).mult := hMaxContactCoverDataIdentity_5.one_le_mult
  have hm₂ : 1 ≤ (MaxContactCoverData.coverTriple S₂ hv₂).mult := hMaxContactCoverDataIdentity_2.one_le_mult
  have hMaxContactCoverDataIdentity_6 : (MaxContactCoverData.coverTriple S₁ hv₁).dim ≤ S₁.dim :=
    hstar0.krullDimSuccLeDim S₁ hv₁
  have hMaxContactCoverDataIdentity_4 : (MaxContactCoverData.coverTriple S₂ hv₂).dim ≤ S₂.dim :=
    hstar0.krullDimSuccLeDim S₂ hv₂
  have hAlgebraicGeometryLocallyOf_3 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactCoverData.coverTriple S₁ hv₁).objSpec],
      IsMaxContactHypersurface (MaxContactCoverData.coverTriple S₁ hv₁).base
        (MaxContactCoverData.coverTriple S₁ hv₁).objSpec
        (MaxContactCoverData.coverTriple S₁ hv₁).ideal
        (MaxContactCoverData.coverTriple S₁ hv₁).mult
        (MaxContactCoverData.coverMaxContactIdeal S₁ hv₁) := by
    intro _inst
    exact hstar0.coverContact_admissible S₁ hv₁ hMaxContactCoverDataIdentity
  have hAlgebraicGeometryLocallyOf_4 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactCoverData.coverTriple S₂ hv₂).objSpec],
      IsMaxContactHypersurface (MaxContactCoverData.coverTriple S₂ hv₂).base
        (MaxContactCoverData.coverTriple S₂ hv₂).objSpec
        (MaxContactCoverData.coverTriple S₂ hv₂).ideal
        (MaxContactCoverData.coverTriple S₂ hv₂).mult
        (MaxContactCoverData.coverMaxContactIdeal S₂ hv₂) := by
    intro _inst
    exact hstar0.coverContact_admissible S₂ hv₂ hMaxContactCoverDataIdentity_3
  have hInStrictNormalCrossing_5 : InStrictNormalCrossingPosition (MaxContactCoverData.coverTriple S₁ hv₁).objSpec
      [MaxContactCoverData.coverMaxContactIdeal S₁ hv₁] := hstar0.coverContact_snc S₁ hv₁ hMaxContactCoverDataIdentity
  have hInStrictNormalCrossing_4 : InStrictNormalCrossingPosition (MaxContactCoverData.coverTriple S₂ hv₂).objSpec
      [MaxContactCoverData.coverMaxContactIdeal S₂ hv₂] := hstar0.coverContact_snc S₂ hv₂ hMaxContactCoverDataIdentity_3
  have hDNeTop_2 : ∀ D ∈ (MaxContactCoverData.coverTriple S₁ hv₁).boundary, D ≠ ⊤ :=
    coverTriple_boundary_ne_top S₁ hv₁ hDNeTop
  have hDNeTop_5 : ∀ D ∈ (MaxContactCoverData.coverTriple S₂ hv₂).boundary, D ≠ ⊤ :=
    coverTriple_boundary_ne_top S₂ hv₂ hDNeTop_3
  have hMaxContactCoverDataCover : ((MaxContactCoverData.coverTriple S₁ hv₁).pullbackAlong Q
      (π₁ ≫ (MaxContactCoverData.coverTriple S₁ hv₁).objSpec) π₁).IsAdmissibleImpl :=
    hinImpl.valid_pullbackAlong (MaxContactCoverData.coverTriple S₁ hv₁) hMaxContactCoverDataIdentity_5 Q
      (π₁ ≫ (MaxContactCoverData.coverTriple S₁ hv₁).objSpec) π₁ rfl
  have hSmoothPullbackTripleEqBy_2 : (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).IsAdmissibleImpl := by
    rw [smoothPullbackTriple_eq_dropTrivialBoundary]
    exact htv _ hMaxContactCoverDataCover
  have hSmoothPullbackTripleEqBy : (smoothPullbackTriple (MaxContactCoverData.coverTriple S₂ hv₂) π₂).IsAdmissibleImpl := by
    rw [hdeleq]
    exact hSmoothPullbackTripleEqBy_2
  have withBoundary_4 : (smoothPullbackTriple (MaxContactCoverData.coverTriple S₂ hv₂) π₂).dim ≤ S₂.dim := by
    rw [hdeleq]
    exact hdim
  have hSmoothPullbackTripleMax : ∀ x : ↥(smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).scheme,
      orderAt (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).ideal x
        ≤ ((smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).mult : ℕ∞) :=
    fun x => BoundarySeparationBaseChange.orderAt_pullbackTriple_le_mult (MaxContactCoverData.coverTriple S₁ hv₁) π₁ hMaxContactCoverDataIdentity_5 maxContactCoverDataCoverTriple_2 x
  have hAlgebraicGeometryLocallyOf_2 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).objSpec],
      IsMaxContactHypersurface (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).base
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).objSpec
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).ideal
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).mult
        ((MaxContactCoverData.coverMaxContactIdeal S₁ hv₁).comap π₁) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₁ ≫ (MaxContactCoverData.coverTriple S₁ hv₁).objSpec) := inst
    exact hAdm (MaxContactCoverData.coverTriple S₁ hv₁).base
      (MaxContactCoverData.coverTriple S₁ hv₁).scheme (MaxContactCoverData.coverTriple S₁ hv₁).objSpec
      Q π₁ (MaxContactCoverData.coverTriple S₁ hv₁).ideal (MaxContactCoverData.coverTriple S₁ hv₁).mult
      hm₁ (MaxContactCoverData.coverMaxContactIdeal S₁ hv₁) hAlgebraicGeometryLocallyOf_3
  have hAlgebraicGeometryLocallyOf_6 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (smoothPullbackTriple (MaxContactCoverData.coverTriple S₂ hv₂) π₂).objSpec],
      IsMaxContactHypersurface (smoothPullbackTriple (MaxContactCoverData.coverTriple S₂ hv₂) π₂).base
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₂ hv₂) π₂).objSpec
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₂ hv₂) π₂).ideal
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₂ hv₂) π₂).mult
        ((MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₂ ≫ (MaxContactCoverData.coverTriple S₂ hv₂).objSpec) := inst
    exact hAdm (MaxContactCoverData.coverTriple S₂ hv₂).base
      (MaxContactCoverData.coverTriple S₂ hv₂).scheme (MaxContactCoverData.coverTriple S₂ hv₂).objSpec
      Q π₂ (MaxContactCoverData.coverTriple S₂ hv₂).ideal (MaxContactCoverData.coverTriple S₂ hv₂).mult
      hm₂ (MaxContactCoverData.coverMaxContactIdeal S₂ hv₂) hAlgebraicGeometryLocallyOf_4
  have hInStrictNormalCrossing : InStrictNormalCrossingPosition (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).objSpec
      [(MaxContactCoverData.coverMaxContactIdeal S₁ hv₁).comap π₁] :=
    inStrictNormalCrossingPosition_comap_singleton (MaxContactCoverData.coverTriple S₁ hv₁).objSpec π₁
      (MaxContactCoverData.coverMaxContactIdeal S₁ hv₁) hInStrictNormalCrossing_5
  have hInStrictNormalCrossing_2 : InStrictNormalCrossingPosition (smoothPullbackTriple (MaxContactCoverData.coverTriple S₂ hv₂) π₂).objSpec
      [(MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂] :=
    inStrictNormalCrossingPosition_comap_singleton (MaxContactCoverData.coverTriple S₂ hv₂).objSpec π₂
      (MaxContactCoverData.coverMaxContactIdeal S₂ hv₂) hInStrictNormalCrossing_4
  have hA : IsPullbackBlowupSequence π₁
      (MaxContactReduction.reduceAlongHypersurface hinv S₂ (lowerDimensionalFamily A S₂)
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁)
        ((MaxContactCoverData.coverMaxContactIdeal S₁ hv₁).comap π₁)).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactCoverData.coverMarkedBlowupData S₁ hv₁ hinv (lowerDimensionalFamily A S₁)).toSequenceOfBlowupsAux :=
    hdel hstar0 hinImpl hMC hAdm hmono B hspec hshift S₁ S₂ hP₁ hP₂
      (MaxContactCoverData.coverTriple S₁ hv₁) hMaxContactCoverDataIdentity_5 maxContactCoverDataCoverTriple_2 hMaxContactCoverDataIdentity_6
      (MaxContactCoverData.coverMaxContactIdeal S₁ hv₁) hAlgebraicGeometryLocallyOf_3 hInStrictNormalCrossing_5 hDNeTop_2 π₁ hSmoothPullbackTripleEqBy_2 hdim hAlgebraicGeometryLocallyOf_2 hInStrictNormalCrossing
  have hB : IsPullbackBlowupSequence π₂
      (MaxContactReduction.reduceAlongHypersurface hinv S₂ (lowerDimensionalFamily A S₂)
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₂ hv₂) π₂)
        ((MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂)).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactCoverData.coverMarkedBlowupData S₂ hv₂ hinv (lowerDimensionalFamily A S₂)).toSequenceOfBlowupsAux :=
    hdel hstar0 hinImpl hMC hAdm hmono B hspec hshift S₂ S₂ hP₂ hP₂
      (MaxContactCoverData.coverTriple S₂ hv₂) hMaxContactCoverDataIdentity_2 maxContactCoverDataCoverTriple hMaxContactCoverDataIdentity_4
      (MaxContactCoverData.coverMaxContactIdeal S₂ hv₂) hAlgebraicGeometryLocallyOf_4 hInStrictNormalCrossing_4 hDNeTop_5 π₂ hSmoothPullbackTripleEqBy withBoundary_4 hAlgebraicGeometryLocallyOf_6 hInStrictNormalCrossing_2
  have hu : (MaxContactReduction.reduceAlongHypersurface hinv S₂ (lowerDimensionalFamily A S₂)
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₂ hv₂) π₂)
        ((MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂)).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      = (MaxContactReduction.reduceAlongHypersurface hinv S₂ (lowerDimensionalFamily A S₂)
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁)
        ((MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂)).toMarkedSequenceOfBlowups.toSequenceOfBlowups :=
    eq_of_heq (reduceAlongHypersurface_toSequenceOfBlowups_heq hinv S₂ (lowerDimensionalFamily A S₂) hdeleq
      ((MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂)
      ((MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂) HEq.rfl)
  have hInStrictNormalCrossing_3 : InStrictNormalCrossingPosition (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).objSpec
      [(MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂] :=
    inStrictNormalCrossingPosition_of_triple_eq hdeleq.symm
      [(MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂]
      [(MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂] HEq.rfl hInStrictNormalCrossing_2
  have hAlgebraicGeometryLocallyOf_5 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).objSpec],
      IsMaxContactHypersurface (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).base
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).objSpec
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).ideal
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁).mult
        ((MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂) := by
    intro inst
    have hft2Impl : AlgebraicGeometry.LocallyOfFiniteType
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₂ hv₂) π₂).objSpec := by
      rw [hdeleq]
      exact inst
    exact isMaxContactHypersurface_of_triple_eq hdeleq.symm inst hft2Impl
      ((MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂)
      ((MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂) HEq.rfl (@hAlgebraicGeometryLocallyOf_6 hft2Impl)
  have hmid : (MaxContactReduction.reduceAlongHypersurface hinv S₂ (lowerDimensionalFamily A S₂)
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁)
        ((MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂)).toMarkedSequenceOfBlowups.toSequenceOfBlowups.IsomorphicImpl_2
      (MaxContactReduction.reduceAlongHypersurface hinv S₂ (lowerDimensionalFamily A S₂)
        (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁)
        ((MaxContactCoverData.coverMaxContactIdeal S₁ hv₁).comap π₁)).toMarkedSequenceOfBlowups.toSequenceOfBlowups :=
    reduceAlongHypersurface_isomorphic_of_isMaxContactHypersurface hinv P hmono A B hspec hshift hstar0
      hinImpl hMC hAdm
      S₂ hP₂ (smoothPullbackTriple (MaxContactCoverData.coverTriple S₁ hv₁) π₁) hSmoothPullbackTripleEqBy_2 hSmoothPullbackTripleMax hdim
      ((MaxContactCoverData.coverMaxContactIdeal S₂ hv₂).comap π₂)
      ((MaxContactCoverData.coverMaxContactIdeal S₁ hv₁).comap π₁)
      hAlgebraicGeometryLocallyOf_5 hInStrictNormalCrossing_3 hAlgebraicGeometryLocallyOf_2 hInStrictNormalCrossing
  have e₂ := IsPullbackBlowupSequence.isomorphicImpl_2 hvv.isPullbackSequenceOfBlowups_withoutIsoBlowups hB
  have e₁ := IsPullbackBlowupSequence.isomorphicImpl_2 hvv'.isPullbackSequenceOfBlowups_withoutIsoBlowups hA
  rw [hu] at e₂
  exact e₂.trans (hmid.trans e₁.symm)

theorem maxContactPrincipalization_isPullbackBlowupSequence_of_smooth
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u})
    (hspec : ∀ j : ℕ, IsBoundaryDivisorReduction P j (A j) B)
    (hshift : IsBoundaryPositionInvariant P A)
    (hstar0 : _root_.FunctorialResolution.MaxContactCoverProperties.{u}) (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u})
    (hMC : BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned.{u})
    (hAdm : BoundarySeparationBaseChange.MaxContactHypersurfaceSmoothPullback.{u})
    (hdel : RootMaxContactCoverProperties hinv P A) (hvan : TrivialOnEmptyOrderLocus hinv P A)
    (hsfImpl : MaxContactCoverProperties hinv P A) (hmdImpl : MarkingDescends hinv P A)
    (hff : CoverFaithfullyFlat.{u} P) (htv : DropTrivialBoundaryAdmissible.{u}) (htm : MarkedOfMarkedDropTrivialBoundary.{u})
    (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) (hP : P T.dim)
    (hordImpl : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    {Y : Scheme.{u}} (qYImpl : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Flat h]
    (hq : h ≫ T.objSpec = qYImpl)
    (E' : List Y.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y qYImpl h).boundary E')
    (hv' : ((T.pullbackAlong Y qYImpl h).withBoundary E').IsAdmissibleImpl)
    (hP' : P ((T.pullbackAlong Y qYImpl h).withBoundary E').dim)
    (htrimv : (MaxContactReduction.dropTrivialBoundary T).IsAdmissibleImpl)
    (hpbv : (dropTrivialBoundaryPullback T qYImpl h E').IsAdmissibleImpl)
    (hqc : AlgebraicGeometry.QuasiCompact
      (Limits.pullback.snd (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T qYImpl h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
        (MaxContactCoverData.coverTriple (MaxContactReduction.dropTrivialBoundary T) htrimv).objSpec))
    (hdimfp : krullDimSucc
        (Limits.pullback (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T qYImpl h E') hpbv ≫ h)
          (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)) ≤
      (T.pullbackAlong Y qYImpl h).dim) :
    IsPullbackBlowupSequence h
      (maxContactPrincipalization hinv A ((T.pullbackAlong Y qYImpl h).withBoundary E')).toSequenceOfBlowups
      (maxContactPrincipalization hinv A T).toSequenceOfBlowups := by
  have horder : CoSupportTunedSheafEqAndOrderLE.{u} :=
    hstar0.tuning.coSupport_tunedSheaf_eq_and_orderLE
  have hOrderAtLeMult_4 : ∀ x : ↥((T.pullbackAlong Y qYImpl h).withBoundary E').scheme,
      orderAt ((T.pullbackAlong Y qYImpl h).withBoundary E').ideal x
        ≤ ((((T.pullbackAlong Y qYImpl h).withBoundary E').mult : ℕ) : ℕ∞) :=
    fun x => BoundarySeparationBaseChange.orderAt_pullbackTriple_le_mult T h hvImpl hordImpl x
  by_cases hOrderAtLeastLocusEqEmpty : orderAtLeastLocus (T.ideal.comap h) T.mult = (∅ : Set ↥Y)
  · have hEraseIdxEqSub :
        (maxContactPrincipalization hinv A ((T.pullbackAlong Y qYImpl h).withBoundary E')).toSequenceOfBlowups.length = 0 :=
      length_eq_zero_of_orderAtLeastLocus_eq_empty hinv P A _ hv' hP' hOrderAtLeMult_4 hOrderAtLeastLocusEqEmpty
    by_cases hOrderAtLeastLocusEqScheme : orderAtLeastLocus T.ideal T.mult = (∅ : Set ↥T.scheme)
    · exact isPullback_of_length_eq_zero_of_length_eq_zero h _ _ hEraseIdxEqSub
        (length_eq_zero_of_orderAtLeastLocus_eq_empty hinv P A T hvImpl hP hordImpl hOrderAtLeastLocusEqScheme)
    · exact hvan T ⟨hP, hordImpl, Set.nonempty_iff_ne_empty.mpr hOrderAtLeastLocusEqScheme, hvImpl⟩ h _ hEraseIdxEqSub hOrderAtLeastLocusEqEmpty
  · have orderAtLeastLocusWithBoundary_2 : (orderAtLeastLocus (T.ideal.comap h) T.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hOrderAtLeastLocusEqEmpty
    have orderAtLeastLocusWithBoundary : (orderAtLeastLocus T.ideal T.mult).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hzeroImpl
      exact hOrderAtLeastLocusEqEmpty (orderAtLeastLocusEqEmpty T hvImpl h hzeroImpl)
    have hypT : OrderReductionHypotheses P T := ⟨hP, hordImpl, orderAtLeastLocusWithBoundary, hvImpl⟩
    have hOrderReductionHypothesesEqHP : OrderReductionHypotheses P ((T.pullbackAlong Y qYImpl h).withBoundary E') := ⟨hP', hOrderAtLeMult_4, orderAtLeastLocusWithBoundary_2, hv'⟩
    obtain ⟨d₁, hd₁, he₁⟩ := exists_isStrictPullback_cover_dropTrivialBoundary hsfImpl hmdImpl htv htm T hypT
    obtain ⟨d₂, hd₂, he₂⟩ := exists_isStrictPullback_cover_dropTrivialBoundary hsfImpl hmdImpl htv htm
      ((T.pullbackAlong Y qYImpl h).withBoundary E') hOrderReductionHypothesesEqHP
    have hMaxContactReductionDrop : MaxContactReduction.dropTrivialBoundary ((T.pullbackAlong Y qYImpl h).withBoundary E')
        = dropTrivialBoundaryPullback T qYImpl h E' :=
      (dropTrivialBoundary_eq_withBoundary_removeUnitIdeals ((T.pullbackAlong Y qYImpl h).withBoundary E')).trans rfl
    have hOrderReductionHypothesesIdentity_2 : OrderReductionHypotheses P (MaxContactReduction.dropTrivialBoundary T) := hypT.maxContactFunctorialityDropTrivial htv
    have hOrderReductionHypothesesIdentity : OrderReductionHypotheses P (dropTrivialBoundaryPullback T qYImpl h E') :=
      orderReductionHypotheses_of_eq hMaxContactReductionDrop (hOrderReductionHypothesesEqHP.maxContactFunctorialityDropTrivial htv)
    have hDistEqMulLeMulOfNonnegLeft : IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)
        (MaxContactCoverData.coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) htrimv hinv
          (lowerDimensionalFamily A (MaxContactReduction.dropTrivialBoundary T))).toSequenceOfBlowupsAux d₁.toSequenceOfBlowupsAux := hd₁
    have hDistIdentity_21 : IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T qYImpl h E') hpbv)
        (MaxContactCoverData.coverMarkedBlowupData (dropTrivialBoundaryPullback T qYImpl h E') hpbv hinv
          (lowerDimensionalFamily A (dropTrivialBoundaryPullback T qYImpl h E'))).toSequenceOfBlowupsAux d₂.toSequenceOfBlowupsAux :=
      isStrictPullback_coverMarkedSequence_of_eq_of_heq hinv A hMaxContactReductionDrop ((hOrderReductionHypothesesEqHP.maxContactFunctorialityDropTrivial htv).valid) hpbv d₂ d₂
        HEq.rfl hd₂
    have hAlgebraicGeometryFlat_2 : AlgebraicGeometry.Flat
        (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) :=
      (hff (MaxContactReduction.dropTrivialBoundary T) hOrderReductionHypothesesIdentity_2).2
    have hAlgebraicGeometrySurjective_2 : AlgebraicGeometry.Surjective
        (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) :=
      (hff (MaxContactReduction.dropTrivialBoundary T) hOrderReductionHypothesesIdentity_2).1
    have hAlgebraicGeometryFlat : AlgebraicGeometry.Flat
        (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T qYImpl h E') hpbv) :=
      (hff (dropTrivialBoundaryPullback T qYImpl h E') hOrderReductionHypothesesIdentity).2
    have hAlgebraicGeometrySurjective : AlgebraicGeometry.Surjective
        (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T qYImpl h E') hpbv) :=
      (hff (dropTrivialBoundaryPullback T qYImpl h E') hOrderReductionHypothesesIdentity).1
    have hCenterNeTop : ∀ i, i < (MaxContactCoverData.coverMarkedBlowupData (dropTrivialBoundaryPullback T qYImpl h E') hpbv hinv
          (lowerDimensionalFamily A (dropTrivialBoundaryPullback T qYImpl h E'))).toSequenceOfBlowupsAux.length →
        (MaxContactCoverData.coverMarkedBlowupData (dropTrivialBoundaryPullback T qYImpl h E') hpbv hinv
          (lowerDimensionalFamily A (dropTrivialBoundaryPullback T qYImpl h E'))).toSequenceOfBlowupsAux.center i ≠ ⊤ :=
      fun i hi => hsfImpl.center_ne_top (dropTrivialBoundaryPullback T qYImpl h E') hOrderReductionHypothesesIdentity i hi
    have hAlgebraicGeometrySmooth_2 : AlgebraicGeometry.Smooth
        (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv) :=
      MaxContactCoverData.smooth_coverMap_of_isAdmissible _ htrimv
    have hAlgebraicGeometrySmooth : AlgebraicGeometry.Smooth
        (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T qYImpl h E') hpbv) :=
      MaxContactCoverData.smooth_coverMap_of_isAdmissible _ hpbv
    have hpbf := @smooth_pullback_fst_snd_and_surjective_fst T.scheme Y h ‹AlgebraicGeometry.Smooth h› _ _
      (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)
      (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T qYImpl h E') hpbv)
      hAlgebraicGeometrySmooth_2 hAlgebraicGeometrySmooth hAlgebraicGeometrySurjective_2
    have hbdT : ∀ D ∈ (MaxContactReduction.dropTrivialBoundary T).boundary, D ≠ ⊤ :=
      boundary_ne_top_of_eq (dropTrivialBoundary_eq_withBoundary_removeUnitIdeals T).symm
        (fun D hD => ne_top_of_mem_removeUnitIdeals T.boundary D hD)
    have hbdP : ∀ D ∈ (dropTrivialBoundaryPullback T qYImpl h E').boundary, D ≠ ⊤ :=
      fun D hD => ne_top_of_mem_removeUnitIdeals E' D hD
    have hMaxOrderEqIdentity : MaxOrderEq (MaxContactReduction.dropTrivialBoundary T).ideal (MaxContactReduction.dropTrivialBoundary T).mult :=
      ⟨hOrderReductionHypothesesIdentity_2.orderLE, hOrderReductionHypothesesIdentity_2.coSupport_nonempty⟩
    have hSymplecticGroup : MaxOrderEq (dropTrivialBoundaryPullback T qYImpl h E').ideal
        (dropTrivialBoundaryPullback T qYImpl h E').mult :=
      ⟨hOrderReductionHypothesesIdentity.orderLE, hOrderReductionHypothesesIdentity.coSupport_nonempty⟩
    have maxContactCoverDataCoverTriple_2 := orderAt_coverTriple_le_mult hstar0 horder (MaxContactReduction.dropTrivialBoundary T) htrimv hordImpl hMaxOrderEqIdentity
    have maxContactCoverDataCoverTriple := orderAt_coverTriple_le_mult hstar0 horder (dropTrivialBoundaryPullback T qYImpl h E') hpbv
      hOrderAtLeMult_4 hSymplecticGroup
    have hdeleq := @smoothPullbackTriple_coverTriple_eq T Y qYImpl h ‹AlgebraicGeometry.Smooth h› hq E' hE
      htrimv hpbv hAlgebraicGeometrySurjective hpbf.2.2
    rw [he₁, he₂]
    refine isPullback_of_faithfullyFlat_covers h
      (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv)
      (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T qYImpl h E') hpbv)
      hAlgebraicGeometryFlat_2 hAlgebraicGeometrySurjective_2 hAlgebraicGeometryFlat hAlgebraicGeometrySurjective
      (MaxContactCoverData.coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) htrimv hinv
        (lowerDimensionalFamily A (MaxContactReduction.dropTrivialBoundary T))).toSequenceOfBlowupsAux
      (MaxContactCoverData.coverMarkedBlowupData (dropTrivialBoundaryPullback T qYImpl h E') hpbv hinv
        (lowerDimensionalFamily A (dropTrivialBoundaryPullback T qYImpl h E'))).toSequenceOfBlowupsAux
      d₁.toSequenceOfBlowupsAux d₂.toSequenceOfBlowupsAux hDistEqMulLeMulOfNonnegLeft hDistIdentity_21 hCenterNeTop ?_
    intro v v' hvv hvv'
    exact withoutIsoBlowups_isomorphic_of_smoothPullbackTriple_eq hinv P hmono A B hspec hshift hstar0 hinImpl hMC hAdm hdel htv
      (MaxContactReduction.dropTrivialBoundary T) (dropTrivialBoundaryPullback T qYImpl h E') htrimv hpbv hP hP'
      hordImpl hOrderAtLeMult_4 hOrderReductionHypothesesIdentity_2.coSupport_nonempty hOrderReductionHypothesesIdentity.coSupport_nonempty hbdT hbdP
      hAlgebraicGeometrySurjective_2 hAlgebraicGeometrySurjective maxContactCoverDataCoverTriple_2 maxContactCoverDataCoverTriple
      (Limits.pullback.snd (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T qYImpl h E') hpbv ≫ h)
        (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv))
      (Limits.pullback.fst (MaxContactCoverData.coverMapImpl (dropTrivialBoundaryPullback T qYImpl h E') hpbv ≫ h)
        (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrimv))
      hpbf.2.1 hpbf.1 hdeleq hqc hdimfp v v' hvv hvv'

end MaxContactFunctoriality

end FunctorialResolution

end
