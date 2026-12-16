import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformLiftOfClosedImmersion
import R.ResolutionOfSingularities.EtaleCoordinates.HasEtaleCoordCodim
import R.ResolutionOfSingularities.EtaleCoordinates.EtaleChartExistence
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.BlowupsOfSchemes.BlowupSequences.StrictNormalCrossingsNil
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatDescent
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.BlowupsOfSchemes.BlowupSequences.SmoothPullbackAdmissible
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.EtaleCoordinates.ClosedImmersionKrullDim
import R.BlowupsOfSchemes.BlowupSequences.HypersurfaceFiberCodim
import R.BlowupsOfSchemes.BlowupSequences.HypersurfaceScheme
import R.BlowupsOfSchemes.BlowupSequences.MaximalContactCover
import R.BlowupsOfSchemes.BlowupSequences.DisjointUnionCover
import R.BlowupsOfSchemes.BlowupSequences.IsoBlowupPushforward
import R.BlowupsOfSchemes.BlowupSequences.PushforwardComposition
import R.BlowupsOfSchemes.BlowupSequences.PushforwardFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.PushforwardUniqueness
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.BlowupsOfSchemes.BlowupSequences.IsomorphismTransport
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.BlowupsOfSchemes.EmbeddedResolution.PrincipalizationConstruction
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientEmbedding
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedSequenceTransforms
import R.BlowupsOfSchemes.BlowupSequences.SequenceIsomorphism
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

def AdmissibilityStableUnderSmoothPullback : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.objSpec = q → (T.pullbackAlong Y q h).IsAdmissibleImpl

theorem isAdmissible_pullbackAlong_of_smooth_2 : AdmissibilityStableUnderSmoothPullback.{u} := by
  intro T hV Y q h hs hqc hq
  have := hs
  have := hqc
  exact MarkedIdealWithBoundary.isAdmissible_pullbackAlong_of_smooth T hV Y q h hq

private theorem maxOrderReduction_outputLevelData_eq_markedBlowupSeq (rulesImpl : PrincipalizationRules.{u}) (k : Type u) [Field k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (N : ℕ) (h : krullDimSucc X ≤ N) :
    (rulesImpl.outputLevelData N).maxOrderRed (markedTripleOrderOne k X p I E) = rulesImpl.markedBlowupSeq k X p I E :=
  rulesImpl.outputLevelData_maxOrderReduction_eq_at_dim (markedTripleOrderOne k X p I E) h

private theorem ofSequenceOfBlowups_toSequenceOfBlowups_isomorphic {X : Scheme.{u}} (s : SequenceOfBlowups X) :
    (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.IsomorphicImpl_2 s := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · exact Category.id_comp _
  · intro i hi
    simp only [BlowupSequenceData.toSequenceOfBlowups_blowupMorphism, BlowupSequenceData.ofSequenceOfBlowups_blowupMorphism, Iso.refl_hom]
    exact (Category.id_comp (s.transitionMapSucc i)).trans (Category.comp_id (s.transitionMapSucc i)).symm
  · intro i hi
    exact Scheme.IdealSheafData.comap_id _

private theorem isPushforwardSequenceOfBlowups_congr_hom {S X : Scheme.{u}} {f g : S ⟶ X}
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : f = g) {BSImpl : SequenceOfBlowups S} {BsImpl : SequenceOfBlowups X}
    (hp : IsPushforwardBlowupSeq f BSImpl BsImpl) : IsPushforwardBlowupSeq g BSImpl BsImpl := by
  subst h
  exact hp

private theorem isLocallyNoetherian_schemeAt_2 {X : Scheme.{u}} (s : SequenceOfBlowups X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsLocallyNoetherian (s.schemeAt i) := by
  have := isNoetherian_schemeAt_3 s i hi
  infer_instance

private theorem nonzeroOnComponents_ker_of_hasEtaleCoordCodim {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion τ] [AlgebraicGeometry.IsNoetherian X'] {c : ℕ}
    (hc : 1 ≤ c) (hcod : HasEtaleCoordCodim p τ c) :
    NonzeroOnComponents (Scheme.Hom.ker τ) := by
  refine nonzeroOnComponents_of_locally_eq_coordIdeal p (Scheme.Hom.ker τ)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  have hsupp := Scheme.Hom.support_ker τ
  have hy' : y ∈ closure (Set.range (⇑τ)) := by
    rw [← hsupp]
    exact hy
  have hclImpl : IsClosed (Set.range (⇑τ)) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ).isClosed_range
  rw [hclImpl.closure_eq] at hy'
  obtain ⟨x, rfl⟩ := hy'
  obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := hcod x
  exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩

namespace MaximalContactCover

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem isNoetherian_disjointUnion [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : MaximalContactCover p τ I c) :
    AlgebraicGeometry.IsNoetherian C.toCoverData.disjointUnionImpl :=
  isNoetherian_of_locallyOfFiniteType (C.proj ≫ p)

instance instIsNoetherianTotal [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : MaximalContactCover p τ I c) :
    AlgebraicGeometry.IsNoetherian C.toCoverData.disjointUnionImpl :=
  isNoetherian_disjointUnion C

theorem isNoetherian_subscheme_iInfImageIdeal [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : MaximalContactCover p τ I c) :
    AlgebraicGeometry.IsNoetherian C.toCoverData.iInfImageIdeal.subscheme := by
  have := isNoetherian_disjointUnion C
  exact isNoetherian_of_locallyOfFiniteType C.toCoverData.iInfImageIdeal.subschemeι

instance instIsNoetherianSubschemeGlueIdeal [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : MaximalContactCover p τ I c) :
    AlgebraicGeometry.IsNoetherian C.toCoverData.iInfImageIdeal.subscheme :=
  isNoetherian_subscheme_iInfImageIdeal C

end MaximalContactCover

private def IsClosedEmbeddingCompatibleInCodim (rulesImpl : PrincipalizationRules.{u}) (c : ℕ) : Prop :=
  ∀ (k : Type u) [Field k], CharZero k → ∀ (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (p' : X' ⟶ Spec (CommRingCat.of k)) (j : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion j],
    AlgebraicGeometry.Smooth p → AlgebraicGeometry.LocallyOfFiniteType p →
    AlgebraicGeometry.QuasiCompact p → AlgebraicGeometry.Smooth p' →
    AlgebraicGeometry.LocallyOfFiniteType p' → AlgebraicGeometry.QuasiCompact p' →
    j ≫ p' = p → 1 ≤ c → HasEtaleCoordCodim p' j c →
    ∀ I : X.IdealSheafData, NonzeroOnComponents I → NonzeroOnComponents (imageIdealSheaf j I) →
      IsPushforwardBlowupSeq j (rulesImpl.markedBlowupSeq k X p I []).toSequenceOfBlowups
        (rulesImpl.markedBlowupSeq k X' p' (imageIdealSheaf j I) []).toSequenceOfBlowups

private theorem commutesWithClosedImmersion_forall_codim (rulesImpl : PrincipalizationRules.{u}) (hB : rulesImpl.ReducesInductivelyOnDimension)
    (hpvImpl : AdmissibilityStableUnderSmoothPullback.{u}) : ∀ c : ℕ, IsClosedEmbeddingCompatibleInCodim rulesImpl c := by
  intro c
  induction c with
  | zero =>
      intro k _ _ X X' p p' j _ _ _ _ _ _ _ _ hc
      exact absurd hc (by omega)
  | succ c' ih =>
      intro k _ hcz X X' p p' j hji hsmImpl hft hqc hsmImpl_2 hftImpl hqc' hjpImpl hc hcod I hI hIim
      have := hcz
      have := hsmImpl
      have := hft
      have := hqc
      have := hsmImpl_2
      have := hftImpl
      have := hqc'
      have hNX : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
      have hNX' : AlgebraicGeometry.IsNoetherian X' := isNoetherian_of_locallyOfFiniteType p'
      have hvX : (markedTripleOrderOne k X p I []).IsAdmissibleImpl :=
        markedTripleOrderOne_isAdmissible k X p I hI [] (inStrictNormalCrossingPosition_nil p)
      have hvX' : (markedTripleOrderOne k X' p' (imageIdealSheaf j I) []).IsAdmissibleImpl :=
        markedTripleOrderOne_isAdmissible k X' p' (imageIdealSheaf j I) hIim [] (inStrictNormalCrossingPosition_nil p')
      rcases isEmpty_or_nonempty ↥X with hXe | hXne
      · have := hXe
        have hIsub : IsEmpty ↥I.subscheme := Function.isEmpty (fun y => I.subschemeι y)
        have himgImpl : imageIdealSheaf j I = ⊤ := by
          rw [Scheme.IdealSheafData.eq_top_iff_support_eq_empty, imageIdealSheaf_eq_ker j I,
            Scheme.Hom.support_ker (I.subschemeι ≫ j), Set.range_eq_empty, closure_empty]
        have hcs1 : orderAtLeastLocus I 1 = (∅ : Set ↥X) := Set.eq_empty_of_isEmpty _
        have hcs2 : orderAtLeastLocus (imageIdealSheaf j I) 1 = (∅ : Set ↥X') := by
          rw [himgImpl]
          exact orderAtLeastLocus_top_eq_empty 1 le_rfl
        have hspec := rulesImpl.isMaxOrderReduction_outputLevelData hB (krullDimSucc X + krullDimSucc X')
        have h1 := hspec.trivial_of_coSupport_empty (markedTripleOrderOne k X p I []) hvX
          (show krullDimSucc X ≤ krullDimSucc X + krullDimSucc X' by omega) hcs1
        have h2 := hspec.trivial_of_coSupport_empty
          (markedTripleOrderOne k X' p' (imageIdealSheaf j I) []) hvX'
          (show krullDimSucc X' ≤ krullDimSucc X + krullDimSucc X' by omega) hcs2
        rw [maxOrderReduction_outputLevelData_eq_markedBlowupSeq rulesImpl k X p I [] (krullDimSucc X + krullDimSucc X')
          (show krullDimSucc X ≤ krullDimSucc X + krullDimSucc X' by omega)] at h1
        rw [maxOrderReduction_outputLevelData_eq_markedBlowupSeq rulesImpl k X' p' (imageIdealSheaf j I) [] (krullDimSucc X + krullDimSucc X')
          (show krullDimSucc X' ≤ krullDimSucc X + krullDimSucc X' by omega)] at h2
        exact IsPushforwardBlowupSeq.of_length_eq_zero j _ _ h1 h2
      · have hch : HasLocalEtaleCharts p' := by
          intro y
          obtain ⟨U, mm, hyU, haff, hNeInProof⟩ := exists_etaleChart_2 p' y
          exact ⟨U, hyU, mm, hNeInProof⟩
        obtain ⟨C⟩ := nonempty_maximalContactCover p' j I (c' + 1) hc hcod hch
        have hNW : AlgebraicGeometry.IsNoetherian C.toCoverData.disjointUnionImpl :=
          MaximalContactCover.isNoetherian_disjointUnion C
        have hNsubH : AlgebraicGeometry.IsNoetherian C.toCoverData.iInfImageIdeal.subscheme :=
          MaximalContactCover.isNoetherian_subscheme_iInfImageIdeal C
        have hNSW : TopologicalSpace.NoetherianSpace ↥C.toCoverData.disjointUnionImpl := inferInstance
        have hNSH : TopologicalSpace.NoetherianSpace ↥C.hypersurfaceScheme := inferInstance
        have hsmH : AlgebraicGeometry.Smooth C.hypersurfaceStructureMap := C.smooth_hypersurfaceStructureMap
        have hsmP : AlgebraicGeometry.Smooth C.proj := by
          rw [C.projEqBlowupSequenceData]
          exact C.toCoverData.smooth_disjointUnionMap
        have hsuP : AlgebraicGeometry.Surjective C.proj := C.surjective_projection
        have hsmSB : AlgebraicGeometry.Smooth C.pullbackFiberToBase := C.smooth_pullbackFiberToBase
        have hsuSB : AlgebraicGeometry.Surjective C.pullbackFiberToBase := C.surjective_pullbackFiberToBase
        have hqcH : AlgebraicGeometry.QuasiCompact C.hypersurfaceStructureMap := inferInstance
        have hqcWp : AlgebraicGeometry.QuasiCompact (C.proj ≫ p') := C.quasiCompact_projection_comp
        have hCIImpl : AlgebraicGeometry.IsClosedImmersion C.toCoverData.iInfImageIdeal.subschemeι :=
          inferInstance
        have hstarw : C.pullbackFiberToBase ≫ j = C.pullbackFiberToTotal ≫ C.proj := C.isPullback_pullbackFiber.w
        have hcompeq : C.pullbackFiberToBase ≫ p = C.pullbackFiberToTotal ≫ (C.proj ≫ p') := by
          rw [← hjpImpl, ← Category.assoc, hstarw, Category.assoc]
        have hqcS : AlgebraicGeometry.QuasiCompact (C.pullbackFiberToBase ≫ p) := by
          rw [hcompeq]
          infer_instance
        obtain ⟨x0⟩ := hXne
        have hNEs : Nonempty ↥C.pullbackFiber := by
          obtain ⟨y, -⟩ := AlgebraicGeometry.Surjective.surj (f := C.pullbackFiberToBase) x0
          exact ⟨y⟩
        have hNEH : Nonempty ↥C.hypersurfaceScheme := by
          obtain ⟨y⟩ := hNEs
          exact ⟨C.pullbackFiberToHypersurface.base y⟩
        have hHW : krullDimSucc C.hypersurfaceScheme < krullDimSucc C.toCoverData.disjointUnionImpl :=
          C.krullDimSucc_hypersurfaceScheme_lt
        obtain ⟨m, hm⟩ : ∃ m : ℕ, m = krullDimSucc X + krullDimSucc X'
            + krullDimSucc C.toCoverData.disjointUnionImpl + krullDimSucc C.pullbackFiber
            + krullDimSucc C.hypersurfaceScheme := ⟨_, rfl⟩
        have hsmjp : AlgebraicGeometry.Smooth (j ≫ p') := by
          rw [hjpImpl]
          infer_instance
        have hkerNZ : NonzeroOnComponents (Scheme.Hom.ker j) :=
          nonzeroOnComponents_ker_of_hasEtaleCoordCodim p' j hc hcod
        have horder : ∀ x : ↥X', orderAt (imageIdealSheaf j I) x ≤ 1 := by
          intro x
          exact orderAt_map_le_one_of_isClosedImmersion p' j hkerNZ I x
        have hfacH : C.pullbackFiberToHypersurface ≫ C.hypersurfaceStructureMap = C.pullbackFiberToBase ≫ p := by
          show C.pullbackFiberToHypersurface ≫ (C.toCoverData.iInfImageIdeal.subschemeι ≫ C.proj ≫ p')
            = C.pullbackFiberToBase ≫ p
          rw [C.pullbackFiberToHypersurfaceEq_2 (C.proj ≫ p'), ← Category.assoc, ← hstarw,
            Category.assoc, hjpImpl]
        have hWideal : (imageIdealSheaf j I).comap C.proj
            = imageIdealSheaf C.toCoverData.iInfImageIdeal.subschemeι C.idealOnHypersurface := by
          rw [← C.comapImageIdealSheaf_eq]
          exact C.comapImageIdealSheaf_eq_imageIdealSheaf_idealOnHypersurface
        have hHideal : C.idealOnHypersurface = imageIdealSheaf C.pullbackFiberToHypersurface (I.comap C.pullbackFiberToBase) :=
          C.idealOnHypersurface_eq_imageIdealSheaf
        have hvW : (markedTripleOrderOne k C.toCoverData.disjointUnionImpl (C.proj ≫ p')
            ((imageIdealSheaf j I).comap C.proj) []).IsAdmissibleImpl :=
          @hpvImpl (markedTripleOrderOne k X' p' (imageIdealSheaf j I) []) hvX' C.toCoverData.disjointUnionImpl
            (C.proj ≫ p') C.proj hsmP hqcWp rfl
        have hvSImpl : (markedTripleOrderOne k C.pullbackFiber (C.pullbackFiberToBase ≫ p)
            (I.comap C.pullbackFiberToBase) []).IsAdmissibleImpl :=
          @hpvImpl (markedTripleOrderOne k X p I []) hvX C.pullbackFiber (C.pullbackFiberToBase ≫ p)
            C.pullbackFiberToBase hsmSB hqcS rfl
        have hNZS : NonzeroOnComponents (I.comap C.pullbackFiberToBase) := hvSImpl.nonzeroOnComponents
        have hcontactNZ : NonzeroOnComponents C.idealOnHypersurface := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.pullbackFiberToHypersurface := C.isIso_pullbackFiberToHypersurface_of_eq_one (by omega)
            have hinv : imageIdealSheaf C.pullbackFiberToHypersurface (I.comap C.pullbackFiberToBase)
                = (I.comap C.pullbackFiberToBase).comap (CategoryTheory.inv C.pullbackFiberToHypersurface) :=
              imageIdealSheaf_eq_comap_inv C.pullbackFiberToHypersurface (I.comap C.pullbackFiberToBase)
            have h2 : NonzeroOnComponents
                ((I.comap C.pullbackFiberToBase).comap (asIso C.pullbackFiberToHypersurface).symm.hom) :=
              nonzeroOnComponents_comap_iso_hom (asIso C.pullbackFiberToHypersurface).symm
                (I.comap C.pullbackFiberToBase) hNZS
            rw [hHideal, hinv]
            exact h2
          · have hcc0 : HasEtaleCoordCodim C.hypersurfaceStructureMap C.pullbackFiberToHypersurface c' :=
              C.hasEtaleCoordCodim_pullbackFiberToHypersurface
            refine C.nonzeroOnComponents_idealOnHypersurface ?_
            intro x
            obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := hcc0 x
            exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩
        have hvH : (markedTripleOrderOne k C.hypersurfaceScheme C.hypersurfaceStructureMap C.idealOnHypersurface []).IsAdmissibleImpl :=
          markedTripleOrderOne_isAdmissible k C.hypersurfaceScheme C.hypersurfaceStructureMap C.idealOnHypersurface hcontactNZ []
            (inStrictNormalCrossingPosition_nil C.hypersurfaceStructureMap)
        have hspec := rulesImpl.isMaxOrderReduction_outputLevelData hB (m + 1)
        have hordspec := rulesImpl.isOrderReduction_outputLevelData hB (m + 1)
        have hA : IsPushforwardBlowupSeq C.pullbackFiberToHypersurface
            (rulesImpl.markedBlowupSeq k C.pullbackFiber (C.pullbackFiberToBase ≫ p) (I.comap C.pullbackFiberToBase) []).toSequenceOfBlowups
            (rulesImpl.markedBlowupSeq k C.hypersurfaceScheme C.hypersurfaceStructureMap C.idealOnHypersurface []).toSequenceOfBlowups := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.pullbackFiberToHypersurface := C.isIso_pullbackFiberToHypersurface_of_eq_one (by omega)
            have hsmoothImpl_2 : AlgebraicGeometry.Smooth C.pullbackFiberToHypersurface := inferInstance
            have hsurjImpl : AlgebraicGeometry.Surjective C.pullbackFiberToHypersurface := inferInstance
            have hcomap : C.idealOnHypersurface.comap C.pullbackFiberToHypersurface = I.comap C.pullbackFiberToBase := by
              rw [hHideal]
              exact imageIdealSheafEqJ C.pullbackFiberToHypersurface (I.comap C.pullbackFiberToBase)
            have hvS' : (markedTripleOrderOne k C.pullbackFiber (C.pullbackFiberToBase ≫ p)
                (C.idealOnHypersurface.comap C.pullbackFiberToHypersurface) []).IsAdmissibleImpl := by
              rw [hcomap]
              exact hvSImpl
            have hspImpl : IsStrictPullbackBlowupSeq C.pullbackFiberToHypersurface
                ((rulesImpl.outputLevelData (m + 1)).maxOrderRed (markedTripleOrderOne k C.pullbackFiber
                  (C.pullbackFiberToBase ≫ p) (C.idealOnHypersurface.comap C.pullbackFiberToHypersurface) [])).toSequenceOfBlowups
                ((rulesImpl.outputLevelData (m + 1)).maxOrderRed (markedTripleOrderOne k C.hypersurfaceScheme
                  C.hypersurfaceStructureMap C.idealOnHypersurface [])).toSequenceOfBlowups :=
              @IsMaxOrderReduction.isStrictPullbackBlowupSeq_of_smooth_surjective _ _ _ hspec
                (markedTripleOrderOne k C.hypersurfaceScheme C.hypersurfaceStructureMap C.idealOnHypersurface []) hvH
                (show krullDimSucc C.hypersurfaceScheme ≤ m + 1 by omega)
                C.pullbackFiber (C.pullbackFiberToBase ≫ p) C.pullbackFiberToHypersurface hsmoothImpl_2 hsurjImpl hfacH hvS'
                (show krullDimSucc C.pullbackFiber ≤ m + 1 by omega)
            rw [hcomap] at hspImpl
            rw [maxOrderReduction_outputLevelData_eq_markedBlowupSeq rulesImpl k C.pullbackFiber (C.pullbackFiberToBase ≫ p)
                (I.comap C.pullbackFiberToBase) [] (m + 1) (by omega),
              maxOrderReduction_outputLevelData_eq_markedBlowupSeq rulesImpl k C.hypersurfaceScheme C.hypersurfaceStructureMap C.idealOnHypersurface []
                (m + 1) (by omega)] at hspImpl
            exact IsPushforwardBlowupSeq.of_isStrictPullback_of_isIso C.pullbackFiberToHypersurface hspImpl
          · have hcc0 : HasEtaleCoordCodim C.hypersurfaceStructureMap C.pullbackFiberToHypersurface c' :=
              C.hasEtaleCoordCodim_pullbackFiberToHypersurface
            rw [hHideal]
            exact ih k hcz C.pullbackFiber C.hypersurfaceScheme (C.pullbackFiberToBase ≫ p) C.hypersurfaceStructureMap
              C.pullbackFiberToHypersurface inferInstance inferInstance hqcS hsmH inferInstance hqcH
              hfacH hc1 hcc0 (I.comap C.pullbackFiberToBase) hNZS
              (by rw [← hHideal]; exact hcontactNZ)
        have hOBW : (markedTripleOrderOne k C.toCoverData.disjointUnionImpl (C.proj ≫ p')
            ((imageIdealSheaf j I).comap C.proj) []).IsOrderBoundedByMult := by
          rw [MarkedIdealWithBoundary.isOrderBoundedByMult_iff]
          intro x
          have h1 : orderAt ((imageIdealSheaf j I).comap C.proj) x ≤ 1 := by
            rw [orderAt_comap k p' C.proj (imageIdealSheaf j I) x]
            exact horder (C.proj.base x)
          refine le_trans h1 (le_of_eq ?_)
          exact Nat.cast_one.symm
        have hdivImpl : IsSmoothDivisor (C.proj ≫ p')
            (Scheme.Hom.ker C.toCoverData.iInfImageIdeal.subschemeι) := by
          rw [Scheme.IdealSheafData.ker_subschemeι]
          exact C.isSmoothDivisorProj
        have hpushHW : IsPushforwardBlowupSeq C.toCoverData.iInfImageIdeal.subschemeι
            ((rulesImpl.inputLevelData (m + 1)).maxOrderRed (markedTripleOrderOne k C.hypersurfaceScheme C.hypersurfaceStructureMap
              C.idealOnHypersurface [])).toSequenceOfBlowups
            ((rulesImpl.outputLevelData (m + 1)).orderRed (markedTripleOrderOne k C.toCoverData.disjointUnionImpl
              (C.proj ≫ p') ((imageIdealSheaf j I).comap C.proj) [])).toSequenceOfBlowups :=
          @IsOrderReduction.pushforward _ _ _ hordspec
            (markedTripleOrderOne k C.toCoverData.disjointUnionImpl (C.proj ≫ p')
              ((imageIdealSheaf j I).comap C.proj) []) hvW
            (show krullDimSucc C.toCoverData.disjointUnionImpl ≤ m + 1 by omega) hOBW rfl rfl
            C.hypersurfaceScheme C.hypersurfaceStructureMap C.toCoverData.iInfImageIdeal.subschemeι hCIImpl rfl hdivImpl
            C.idealOnHypersurface hvH hHW hWideal
        rw [rulesImpl.inputLevelData_succ m, maxOrderReduction_outputLevelData_eq_markedBlowupSeq rulesImpl k C.hypersurfaceScheme C.hypersurfaceStructureMap
          C.idealOnHypersurface [] m (by omega)] at hpushHW
        have hequivW : ((rulesImpl.outputLevelData (m + 1)).maxOrderRed (markedTripleOrderOne k
            C.toCoverData.disjointUnionImpl (C.proj ≫ p') ((imageIdealSheaf j I).comap C.proj) [])).IsomorphicImpl_2
            ((rulesImpl.outputLevelData (m + 1)).orderRed (markedTripleOrderOne k C.toCoverData.disjointUnionImpl
              (C.proj ≫ p') ((imageIdealSheaf j I).comap C.proj) [])).toSequenceOfBlowups :=
          hspec.orderRed_equiv (markedTripleOrderOne k C.toCoverData.disjointUnionImpl (C.proj ≫ p')
            ((imageIdealSheaf j I).comap C.proj) []) hvW
            (show krullDimSucc C.toCoverData.disjointUnionImpl ≤ m + 1 by omega) rfl hOBW
        rw [maxOrderReduction_outputLevelData_eq_markedBlowupSeq rulesImpl k C.toCoverData.disjointUnionImpl (C.proj ≫ p')
          ((imageIdealSheaf j I).comap C.proj) [] (m + 1) (by omega)] at hequivW
        have hpushSubscheme := IsPushforwardBlowupSeq.of_isomorphic C.toCoverData.iInfImageIdeal.subschemeι
          hpushHW (SequenceOfBlowups.IsomorphicImpl_2.symm hequivW)
        have hNtH : ∀ i : ℕ, i ≤ (rulesImpl.markedBlowupSeq k C.hypersurfaceScheme C.hypersurfaceStructureMap
            C.idealOnHypersurface []).toSequenceOfBlowups.length →
            AlgebraicGeometry.IsNoetherian ((rulesImpl.markedBlowupSeq k C.hypersurfaceScheme C.hypersurfaceStructureMap
              C.idealOnHypersurface []).toSequenceOfBlowups.schemeAt i) :=
          fun i hi => isNoetherian_schemeAt_3 _ i hi
        have hNtW : ∀ i : ℕ, i ≤ (rulesImpl.markedBlowupSeq k C.toCoverData.disjointUnionImpl (C.proj ≫ p')
            ((imageIdealSheaf j I).comap C.proj) []).toSequenceOfBlowups.length →
            AlgebraicGeometry.IsNoetherian ((rulesImpl.markedBlowupSeq k C.toCoverData.disjointUnionImpl (C.proj ≫ p')
              ((imageIdealSheaf j I).comap C.proj) []).toSequenceOfBlowups.schemeAt i) :=
          fun i hi => isNoetherian_schemeAt_3 _ i hi
        have hcomp := IsPushforwardBlowupSeq.comp C.pullbackFiberToHypersurface C.toCoverData.iInfImageIdeal.subschemeι
          hNtH hNtW hA hpushSubscheme
        have hcompImpl : IsPushforwardBlowupSeq C.pullbackFiberToTotal
            (rulesImpl.markedBlowupSeq k C.pullbackFiber (C.pullbackFiberToBase ≫ p) (I.comap C.pullbackFiberToBase) []).toSequenceOfBlowups
            (rulesImpl.markedBlowupSeq k C.toCoverData.disjointUnionImpl (C.proj ≫ p')
              ((imageIdealSheaf j I).comap C.proj) []).toSequenceOfBlowups :=
          isPushforwardSequenceOfBlowups_congr_hom C.pullbackFiberToHypersurfaceEq hcomp
        have hres : StrictTransformIsBlowupOfClosedSubscheme.{u} := strictTransformIsBlowupOfClosedSubscheme
        have hcart : EffectiveCartierSupportContainsNoComponent.{u} := effectiveCartierSupportContainsNoComponent
        have hproper := MarkedSequenceOfBlowups.centersContainNoComponent_ofMarkedSequence hcart hvX
          (rulesImpl.markedBlowupSeq k X p I [])
        have htower := isPushforwardBlowupSeq_ambientBlowupSequence j
          (BlowupSequenceData.ofSequenceOfBlowups (rulesImpl.markedBlowupSeq k X p I []).toSequenceOfBlowups) hres
          blowupPreservesNoetherian hproper
        obtain ⟨u0, hpf0⟩ : ∃ u0 : SequenceOfBlowups X',
            IsPushforwardBlowupSeq j (rulesImpl.markedBlowupSeq k X p I []).toSequenceOfBlowups u0 :=
          ⟨_, IsPushforwardBlowupSeq.of_isomorphic_source j (ofSequenceOfBlowups_toSequenceOfBlowups_isomorphic _) htower⟩
        have ht' : IsStrictPullbackBlowupSeq C.proj (u0.baseChangeImpl_2 C.proj) u0 :=
          isStrictPullbackSequenceOfBlowups_baseChange u0 C.proj
        have hsS : IsStrictPullbackBlowupSeq C.pullbackFiberToBase
            ((rulesImpl.outputLevelData (m + 1)).maxOrderRed (markedTripleOrderOne k C.pullbackFiber
              (C.pullbackFiberToBase ≫ p) (I.comap C.pullbackFiberToBase) [])).toSequenceOfBlowups
            ((rulesImpl.outputLevelData (m + 1)).maxOrderRed (markedTripleOrderOne k X p I [])).toSequenceOfBlowups :=
          @IsMaxOrderReduction.isStrictPullbackBlowupSeq_of_smooth_surjective _ _ _ hspec
            (markedTripleOrderOne k X p I []) hvX (show krullDimSucc X ≤ m + 1 by omega)
            C.pullbackFiber (C.pullbackFiberToBase ≫ p) C.pullbackFiberToBase hsmSB hsuSB rfl hvSImpl
            (show krullDimSucc C.pullbackFiber ≤ m + 1 by omega)
        rw [maxOrderReduction_outputLevelData_eq_markedBlowupSeq rulesImpl k C.pullbackFiber (C.pullbackFiberToBase ≫ p) (I.comap C.pullbackFiberToBase) []
            (m + 1) (by omega),
          maxOrderReduction_outputLevelData_eq_markedBlowupSeq rulesImpl k X p I [] (m + 1) (by omega)] at hsS
        have hSW : IsStrictPullbackBlowupSeq C.proj
            ((rulesImpl.outputLevelData (m + 1)).maxOrderRed (markedTripleOrderOne k C.toCoverData.disjointUnionImpl
              (C.proj ≫ p') ((imageIdealSheaf j I).comap C.proj) [])).toSequenceOfBlowups
            ((rulesImpl.outputLevelData (m + 1)).maxOrderRed
              (markedTripleOrderOne k X' p' (imageIdealSheaf j I) [])).toSequenceOfBlowups :=
          @IsMaxOrderReduction.isStrictPullbackBlowupSeq_of_smooth_surjective _ _ _ hspec
            (markedTripleOrderOne k X' p' (imageIdealSheaf j I) []) hvX'
            (show krullDimSucc X' ≤ m + 1 by omega) C.toCoverData.disjointUnionImpl (C.proj ≫ p')
            C.proj hsmP hsuP rfl hvW
            (show krullDimSucc C.toCoverData.disjointUnionImpl ≤ m + 1 by omega)
        rw [maxOrderReduction_outputLevelData_eq_markedBlowupSeq rulesImpl k C.toCoverData.disjointUnionImpl (C.proj ≫ p')
            ((imageIdealSheaf j I).comap C.proj) [] (m + 1) (by omega),
          maxOrderReduction_outputLevelData_eq_markedBlowupSeq rulesImpl k X' p' (imageIdealSheaf j I) [] (m + 1) (by omega)] at hSW
        have hupImpl := IsPushforwardBlowupSeq.of_flat_isPullback j C.pullbackFiberToTotal C.proj C.pullbackFiberToBase
          C.isPullback_pullbackFiber.flip (rulesImpl.markedBlowupSeq k X p I []).toSequenceOfBlowups u0
          (rulesImpl.markedBlowupSeq k C.pullbackFiber (C.pullbackFiberToBase ≫ p) (I.comap C.pullbackFiberToBase) []).toSequenceOfBlowups
          (u0.baseChangeImpl_2 C.proj)
          (fun i hi => isLocallyNoetherian_schemeAt_2 u0 i hi)
          (fun i hi => isLocallyNoetherian_schemeAt_2 (u0.baseChangeImpl_2 C.proj) i hi)
          hpf0 hsS ht'
        have huniq := IsPushforwardBlowupSeq.isomorphicImpl_3 C.pullbackFiberToTotal hupImpl hcompImpl
        have hdesc := IsStrictPullbackBlowupSeq.sizeBound ht' hSW huniq
        exact IsPushforwardBlowupSeq.of_isomorphic j hpf0 hdesc

theorem commutesWithClosedImmersion_of_isCorrect_of_smoothPullback (B : PrincipalizationRules.{u}) (hB : B.ReducesInductivelyOnDimension)
    (hpvImpl : AdmissibilityStableUnderSmoothPullback.{u}) : CommutesWithClosedImmersion.{u} B := by
  intro k ikImpl icz X X' p ism ift iqc p' ism' ift' iqc' j ijImpl hjpImpl c hc hcod I hI hIim _ _
  exact commutesWithClosedImmersion_forall_codim B hB hpvImpl c k icz X X' p p' j ism ift iqc ism' ift' iqc' hjpImpl hc hcod I hI hIim

theorem commutesWithClosedImmersion_of_isCorrect (B : PrincipalizationRules.{u}) (hB : B.ReducesInductivelyOnDimension) :
    CommutesWithClosedImmersion.{u} B :=
  commutesWithClosedImmersion_of_isCorrect_of_smoothPullback B hB isAdmissible_pullbackAlong_of_smooth_2

end FunctorialResolution
