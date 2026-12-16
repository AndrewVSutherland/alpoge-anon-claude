import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.StrictTransforms.CartierDivisorComponents
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.EtaleCoordinates.SchemeMorphismProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.KrullDimClosedSubset
import R.ResolutionOfSingularities.OrderReduction.FiniteKrullDim
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientBlowupSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.LowerBoundaryData
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientEmbedding
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

private theorem topologicalKrullDim_ne_bot_of_nonempty (X : Scheme.{u}) [Nonempty ↥X] :
    topologicalKrullDim ↥X ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (IrreducibleCloseds ↥X) = ⊥ := hb
  have hE : IsEmpty (IrreducibleCloseds ↥X) := Order.krullDim_eq_bot_iff.mp hb'
  obtain ⟨x⟩ := ‹Nonempty ↥X›
  exact hE.false ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

theorem one_le_krullDimSucc (X : Scheme.{u}) [Nonempty ↥X] : 1 ≤ krullDimSucc X := by
  rw [krullDimSucc_eq_withBotSuccToNat_topologicalKrullDim]
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (topologicalKrullDim_ne_bot_of_nonempty X)
  rw [← hn, withBotSuccToNat_coe]
  exact Nat.le_add_left 1 _

theorem krullDimSucc_eq_zero_of_isEmpty (X : Scheme.{u}) [IsEmpty ↥X] : krullDimSucc X = 0 := by
  have hE : IsEmpty (IrreducibleCloseds ↥X) := by
    constructor
    intro C
    obtain ⟨x, -⟩ := C.2.1
    exact isEmptyElim x
  have h : topologicalKrullDim ↥X = ⊥ := Order.krullDim_eq_bot_iff.mpr hE
  rw [krullDimSucc_eq_withBotSuccToNat_topologicalKrullDim, h, withBotSuccToNat_bot]

private theorem subschemeEquivRange {X : Scheme.{u}} (D : X.IdealSheafData) :
    Nonempty (↥D.subscheme ≃ₜ ↥(Set.range ⇑D.subschemeι)) :=
  ⟨(Scheme.Hom.isClosedEmbedding D.subschemeι).toIsEmbedding.toHomeomorph⟩

private theorem isClosedRange_3 {X : Scheme.{u}} (D : X.IdealSheafData) :
    IsClosed (Set.range ⇑D.subschemeι) :=
  (Scheme.Hom.isClosedEmbedding D.subschemeι).isClosed_range

theorem krullDimSucc_subscheme_lt_of_isLocallyGeneratedByNonZeroDivisor (X : Scheme.{u}) [Nonempty ↥X]
    (hfin : topologicalKrullDim ↥X < ⊤) (D : X.IdealSheafData) (hD : IsLocallyGeneratedByNonZeroDivisor D) :
    krullDimSucc D.subscheme < krullDimSucc X := by
  rcases isEmpty_or_nonempty ↥D.subscheme with hem | hNeInProof
  · have := hem
    rw [krullDimSucc_eq_zero_of_isEmpty D.subscheme]
    exact lt_of_lt_of_le Nat.zero_lt_one (one_le_krullDimSucc X)
  · have := hNeInProof
    obtain ⟨e⟩ := subschemeEquivRange D
    have hrange : Set.range ⇑D.subschemeι = (D.support : Set ↥X) :=
      Scheme.IdealSheafData.range_subschemeι D
    refine krullDimSucc_lt_of_homeomorph_isClosed X D.subscheme (Set.range ⇑D.subschemeι)
      (isClosedRange_3 D) ?_ ?_ hfin e
    · exact Set.range_nonempty _
    · intro C hC hsub
      rw [hrange] at hsub
      exact hD.not_irreducibleComponent_subset_support hC hsub

theorem isOpen_setOf_connectedComponent_subset {X : Type u} [TopologicalSpace X]
    [NoetherianSpace X] (P : Set X) : IsOpen {x : X | connectedComponent x ⊆ P} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponent x, ?_, isOpen_connectedComponent_of_noetherianSpace X x,
    mem_connectedComponent⟩
  intro y hy
  show connectedComponent y ⊆ P
  rw [← connectedComponent_eq hy]
  exact hx

theorem isOpenSubsetSubscheme (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] (D : X.IdealSheafData) (P : Set ↥X) :
    IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' P} := by
  have := FunctorialResolution.noetherianSpace_subscheme D
  exact isOpen_setOf_connectedComponent_subset _

theorem centersContainNoComponent_of_isAdmissible (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (_hm : 1 ≤ T.mult)
    (s : T.SequenceOfBlowups_2) : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent :=
  MarkedSequenceOfBlowups.centersContainNoComponent_ofMarkedSequence effectiveCartierSupportContainsNoComponent hV s

theorem isOpen_setOf_connectedComponent_subset_orderAtLeastLocus (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderAtLeastLocus T.ideal T.mult} := by
  have := hV.isNoetherianImpl
  have hN : NoetherianSpace ↥T.scheme := inferInstance
  obtain ⟨e⟩ := subschemeEquivRange (T.boundary.get ⟨j, hj⟩)
  have : NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    noetherianSpace_of_surjective _ e.symm.continuous e.symm.surjective
  exact isOpen_setOf_connectedComponent_subset _

theorem isOpenSubsetBoundary (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderAtLeastLocus T.ideal T.mult} :=
  isOpenSubsetSubscheme T.scheme
    (T.boundary.get ⟨j, hj⟩) (orderAtLeastLocus T.ideal T.mult)

private theorem get_mem_boundary (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
  simp

theorem lowerTriple_dim_lt (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl)
    (hNeInProof : (orderAtLeastLocus T.ideal T.mult).Nonempty) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) :
    (DivisorReduction.restrictToBoundaryDivisor T j hj I₀ E₀).dim < T.dim := by
  obtain ⟨x, -⟩ := hNeInProof
  have : Nonempty ↥T.scheme := ⟨x⟩
  have hsdImpl : IsSmoothDivisor T.objSpec (T.boundary.get ⟨j, hj⟩) :=
    hV.sncImpl.1 _ (get_mem_boundary T j hj)
  have hcart : IsLocallyGeneratedByNonZeroDivisor (T.boundary.get ⟨j, hj⟩) := hsdImpl.1
  have hlt := krullDimSucc_subscheme_lt_of_isLocallyGeneratedByNonZeroDivisor T.scheme
    hV.topologicalKrullDim_lt_top (T.boundary.get ⟨j, hj⟩) hcart
  exact hlt

structure DivisorReductionStepProperties (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) : Prop where
  exists_ideal_mul_preIdeal_pow : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → T.IsOrderBoundedByMult →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        DivisorReduction.containedComponentsIdeal T j hj ^ T.mult * J = T.ideal
  isMarked_pushedTop : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorReduction.containedComponentsIdeal T j hj = ⊤ → (DivisorReduction.restrictToDivisor T j hj).IsAdmissibleImpl →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent),
        (DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
            (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.objSpec T.ideal T.mult T.boundary
  isMarked_pushedPre : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤ →
      ∀ (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj)),
      (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissibleImpl →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent),
        (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
            (DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
              (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).IsMarked
          T.objSpec T.ideal T.mult T.boundary
  isBlowupAlongIdealSheafScheme : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj)
  valid_lowerTop : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorReduction.containedComponentsIdeal T j hj = ⊤ → (DivisorReduction.restrictToDivisor T j hj).IsAdmissibleImpl
  valid_lowerPre : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤ → (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissibleImpl
  orderAt_ctrlIdeal_le_top : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorReduction.containedComponentsIdeal T j hj = ⊤ → (DivisorReduction.restrictToDivisor T j hj).IsAdmissibleImpl →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent) (i : ℕ),
        i ≤ s.length →
        ∀ x : ↥((DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
            (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).obj i),
          orderAt ((DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
            (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).controlledTransform T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  orderAt_ctrlIdeal_le_pre : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤ →
      ∀ (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj)),
      (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissibleImpl →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent) (i : ℕ),
        i ≤ s.length + 1 →
        ∀ x : ↥((BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
            (DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
              (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).obj i),
          orderAt ((BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
            (DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
              (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).controlledTransform T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  coSupport_inter_ker_eq_empty_top : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorReduction.containedComponentsIdeal T j hj = ⊤ → (DivisorReduction.restrictToDivisor T j hj).IsAdmissibleImpl →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent),
        orderAtLeastLocus (s.ideal s.length) T.mult = (∅ : Set ↥(s.schemeAt s.length)) →
        (orderAtLeastLocus ((DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
              (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).controlledTransform T.ideal T.mult s.length) T.mult ∩
            ((Scheme.Hom.ker (DivisorReduction.embeddingIntoAmbient hres hno T j hj
                (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr
                s.length)).support :
              Set ↥((DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
                (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).obj s.length))) = ∅
  coSupport_inter_ker_eq_empty_pre : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤ →
      ∀ (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj)),
      (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissibleImpl →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent),
        orderAtLeastLocus (s.ideal s.length) T.mult = (∅ : Set ↥(s.schemeAt s.length)) →
        (orderAtLeastLocus ((BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
                (DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
                  (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).controlledTransform T.ideal T.mult
              (s.length + 1)) T.mult ∩
            ((Scheme.Hom.ker (DivisorReduction.embeddingIntoAmbient hres hno T j hj
                (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr
                s.length)).support :
              Set ↥((DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
                (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr).obj s.length))) = ∅
  isPullbackSeq_ambientTower : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : BlowupSequenceData S) (d' : BlowupSequenceData S') (hc : d.CentersContainNoComponent)
        (hc' : d'.CentersContainNoComponent),
        IsPullbackBlowupSequence ψ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux →
        IsPullbackBlowupSequence φ (ambientBlowupSequence σ' d' hres hno hc').toSequenceOfBlowupsAux
          (ambientBlowupSequence σ d hres hno hc).toSequenceOfBlowupsAux
  isStrictPullbackSeq_ambientTower : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : BlowupSequenceData S) (d' : BlowupSequenceData S') (hc : d.CentersContainNoComponent)
        (hc' : d'.CentersContainNoComponent),
        IsStrictPullbackBlowupSeq ψ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux →
        IsStrictPullbackBlowupSeq φ (ambientBlowupSequence σ' d' hres hno hc').toSequenceOfBlowupsAux
          (ambientBlowupSequence σ d hres hno hc).toSequenceOfBlowupsAux
  comap_ctrlIdeal_top : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorReduction.containedComponentsIdeal T j hj = ⊤ → (DivisorReduction.restrictToDivisor T j hj).IsAdmissibleImpl →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups_2)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent) (i : ℕ),
        i ≤ s.length →
        ((DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
              (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).controlledTransform T.ideal T.mult i).comap
            (DivisorReduction.embeddingIntoAmbient hres hno T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
              (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr i) = s.ideal i
  comap_ctrlIdeal_pre : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤ →
      ∀ (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj)),
      (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissibleImpl →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent) (i : ℕ),
        i ≤ s.length →
        ((BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb
              (DivisorReduction.ambientBlowupSeq hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
                (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).controlledTransform T.ideal T.mult
              (i + 1)).comap
            (DivisorReduction.embeddingIntoAmbient hres hno T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
              (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr i) = s.ideal i
  preIdeal_baseChange : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L), (T.baseChangeImpl L f).IsAdmissibleImpl →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.baseChangeImpl L f).boundary.length),
      DivisorReduction.containedComponentsIdeal (T.baseChangeImpl L f) j hj' =
        (DivisorReduction.containedComponentsIdeal T j hj).comap
          (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
  preIdeal_pullbackAlong : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.objSpec = q →
      (T.pullbackAlong Y q h).IsAdmissibleImpl →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.pullbackAlong Y q h).boundary.length),
      DivisorReduction.containedComponentsIdeal (T.pullbackAlong Y q h) j hj' =
        (DivisorReduction.containedComponentsIdeal T j hj).comap h
  preIdeal_eq_top_of_imageIdeal : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData), T.mult = 1 →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.objSpec) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).IsAdmissibleImpl →
      T.ideal = imageIdealSheaf (T.boundary.get ⟨j, hj⟩).subschemeι J →
      DivisorReduction.containedComponentsIdeal T j hj = ⊤
  smooth_preIdeal : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AlgebraicGeometry.Smooth
        ((DivisorReduction.containedComponentsIdeal T j hj).subschemeι ≫ T.objSpec)
  hasStrictNormalCrossingsWith_2 : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      HasStrictNormalCrossingsWith T.objSpec (DivisorReduction.containedComponentsIdeal T j hj) T.boundary
  support_preIdeal_subset : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      (((DivisorReduction.containedComponentsIdeal T j hj).support : Set ↥T.scheme)) ⊆
        orderAtLeastLocus T.ideal T.mult

theorem DivisorReductionStepProperties.toDualDualConeConditionFreeRingData {hres : StrictTransformIsBlowupOfClosedSubscheme.{u}}
    {hno : BlowupPreservesNoetherian.{u}} (h : DivisorReductionStepProperties hres hno) :
    DivisorReductionTerminationProperties hres hno where
  exists_ideal_mul_preIdeal_pow := h.exists_ideal_mul_preIdeal_pow
  isMarked_pushedTop := h.isMarked_pushedTop
  isMarked_pushedPre := h.isMarked_pushedPre
  isBlowupAlongIdealSheafScheme := h.isBlowupAlongIdealSheafScheme
  lowerTriple_dim_lt := fun T hV hNeInProof j hj I₀ E₀ => lowerTriple_dim_lt T hV hNeInProof j hj I₀ E₀
  valid_lowerTop := h.valid_lowerTop
  valid_lowerPre := h.valid_lowerPre
  orderAt_ctrlIdeal_le_top := h.orderAt_ctrlIdeal_le_top
  orderAt_ctrlIdeal_le_pre := h.orderAt_ctrlIdeal_le_pre
  coSupport_inter_ker_eq_empty_top := h.coSupport_inter_ker_eq_empty_top
  coSupport_inter_ker_eq_empty_pre := h.coSupport_inter_ker_eq_empty_pre
  properCenters := fun T hV hm s => centersContainNoComponent_of_isAdmissible T hV hm s
  isPullbackSeq_ambientTower := h.isPullbackSeq_ambientTower
  isStrictPullbackSeq_ambientTower := h.isStrictPullbackSeq_ambientTower
  comap_ctrlIdeal_top := h.comap_ctrlIdeal_top
  comap_ctrlIdeal_pre := h.comap_ctrlIdeal_pre
  preIdeal_baseChange := h.preIdeal_baseChange
  preIdeal_pullbackAlong := h.preIdeal_pullbackAlong
  preIdeal_eq_top_of_imageIdeal := h.preIdeal_eq_top_of_imageIdeal
  isOpen_setOf_connectedComponent_subset_orderAtLeastLocus := fun T hV j hj => isOpen_setOf_connectedComponent_subset_orderAtLeastLocus T hV j hj
  smooth_preIdeal := h.smooth_preIdeal
  hasStrictNormalCrossingsWith_2 := h.hasStrictNormalCrossingsWith_2
  support_preIdeal_subset := h.support_preIdeal_subset

end FunctorialResolution

end
