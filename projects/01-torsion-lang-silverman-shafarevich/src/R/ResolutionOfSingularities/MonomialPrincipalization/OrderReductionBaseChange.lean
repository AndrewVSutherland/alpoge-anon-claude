import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderAtMultiplicativity
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatBaseChange
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedPullbackSquare
import R.ResolutionOfSingularities.MonomialPrincipalization.GeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderAlongBlowupSequence
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionResolution
import R.ResolutionOfSingularities.MonomialPrincipalization.RecursivePrincipalizationPullback
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionAlgorithm
import R.ResolutionOfSingularities.MonomialPrincipalization.SequencePrefix
import R.ResolutionOfSingularities.MonomialPrincipalization.NonMonomialOrderReduction
import R.ResolutionOfSingularities.MonomialPrincipalization.CompanionIdealReduction
import R.ResolutionOfSingularities.MonomialPrincipalization.DisjointCentersPullback
import R.ResolutionOfSingularities.MonomialPrincipalization.SequenceOfBlowupsPullback
import R.ResolutionOfSingularities.MonomialPrincipalization.MapToEarlierScheme
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.ResolutionOfSingularities.MonomialPrincipalization.LocallyMonomial
import R.ResolutionOfSingularities.MonomialPrincipalization.ComapSubmodule
import R.ResolutionOfSingularities.MonomialPrincipalization.BoundaryRelabeling
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedSequenceTransforms
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

private theorem isNoetherian_schemeAt_of_isAdmissible (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissibleImpl)
    (u : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsNoetherian (u.obj i) := by
  have hlen : i ≤ u.toMarkedSequenceOfBlowups.length := hi.trans_eq (MarkedBlowupSequenceData.toMarkedSequence_length u).symm
  have h := MarkedSequenceOfBlowups.isNoetherian_schemeAt effectiveCartierSupportContainsNoComponent hT u.toMarkedSequenceOfBlowups i hlen
  rwa [MarkedBlowupSequenceData.toMarkedSequence_schemeAt] at h

private theorem nonempty_sequenceOfBlowupsPullback_of_length_eq_zero {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hflatImpl : AlgebraicGeometry.Flat g) (sD : SequenceOfBlowups X) (sU : SequenceOfBlowups Y)
    (hD : sD.length = 0) (hU : sU.length = 0) :
    Nonempty (SequenceOfBlowupsPullback g sU sD) := by
  have := hflatImpl
  refine ⟨SequenceOfBlowupsPullback.ofBlowupDataOfSeq (SequenceOfBlowupsPullback.ofCentersMissImage g (BlowupSequenceData.ofSequenceOfBlowups sD) ?_
    (BlowupSequenceData.ofSequenceOfBlowups sU) ?_)⟩
  · intro i hi
    rw [BlowupSequenceData.ofSequenceOfBlowups_length sD, hD] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact (BlowupSequenceData.ofSequenceOfBlowups_length sU).trans hU

private theorem length_nonMonomialOrderReductionIter_zero (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : (S : MarkedIdealWithBoundary.{u}) → S.dim ≤ T.dim → S.SequenceOfBlowups_2) :
    (nonMonomialOrderReductionIter hinv T rc 0).toMarkedSequenceOfBlowups.toSequenceOfBlowups.length = 0 := by
  have h : (nonMonomialOrderReductionIter hinv T rc 0).length = 0 := by
    rw [nonMonomialOrderReductionIter_zero, emptyMarkedBlowupSequenceData_length]
  exact (MarkedBlowupSequenceData.toMarkedSequence_length (nonMonomialOrderReductionIter hinv T rc 0)).trans h

private theorem markedDataOfSeq_ne_none_of_isMarked {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : MarkedSequenceOfBlowups (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (MarkedBlowupSequenceData.ofMarkedSequence σ).IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    markedDataOfSeq s J μ σ ≠ none := by
  have he : markedDataOfSeq s J μ σ = some ((MarkedBlowupSequenceData.ofMarkedSequence σ).toMarkedBlowupSequenceData
      (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
    unfold markedDataOfSeq
    exact dif_pos hm
  rw [he]
  exact Option.some_ne_none _

private theorem lastIdeal_and_boundary_comap_of_flat {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ X}
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (s' : MarkedBlowupSequenceData q I' m' E') (hm : m' = m)
    (c : SequenceOfBlowupsPullback g s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
    (hflatImpl : AlgebraicGeometry.Flat g)
    (hI : I' = I.comap g)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary E' (E.map fun D => D.comap g))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.lastMap ∧
      MarkedIdealWithBoundary.SameNontrivialBoundary (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.lastMap) := by
  subst hm
  have := hflatImpl
  exact SequenceOfBlowupsPullback.ideal_boundary_last_eq_comap_lastMap s s' c hI hE hN hN'

private theorem extendByNonMonomialPart_sequenceOfBlowupsPullback_cases (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u})
    (n : ℕ) (A B : PrincipalizationAssignment.{u}) (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    (T T' : MarkedIdealWithBoundary.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.IsAdmissibleImpl) (hT' : T'.IsAdmissibleImpl) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal_2 : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedIdealWithBoundary.SameNontrivialBoundary T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeCompatible hinv A n T g T'.base T'.objSpec)
    (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.objSpec T'.ideal T'.mult T'.boundary)
    (c : SequenceOfBlowupsPullback g s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
    (hcont : NonMonomialOrderReductionContinues T s) :
    (NonMonomialOrderReductionContinues T' s' ∧ Nonempty (SequenceOfBlowupsPullback g
        (extendByNonMonomialPart hinv T' (principalizationOfDimLe T' A) s').toMarkedSequenceOfBlowups.toSequenceOfBlowups
        (extendByNonMonomialPart hinv T (principalizationOfDimLe T A) s).toMarkedSequenceOfBlowups.toSequenceOfBlowups)) ∨
      Nonempty (SequenceOfBlowupsPullback g s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups
        (extendByNonMonomialPart hinv T (principalizationOfDimLe T A) s).toMarkedSequenceOfBlowups.toSequenceOfBlowups) := by
  classical
  obtain ⟨hlastIdeal, hsameBoundary⟩ :=
    lastIdeal_and_boundary_comap_of_flat s s' hmult c hbc.flat hideal_2 hbdry
      (isNoetherian_schemeAt_of_isAdmissible T hT s) (isNoetherian_schemeAt_of_isAdmissible T' hT' s')
  have hle : maxOrderNonMonomial T' s' ≤ maxOrderNonMonomial T s :=
    maxOrderNonMonomial_le_of_pullback hG hinv n A T T' g hT hT' hdim hdim' hmult hideal_2 hbdry hbc
      s s' c hlastIdeal hsameBoundary
  have hNM : lastNonMonomialPart T' s' = (lastNonMonomialPart T s).comap c.lastMap :=
    lastNonMonomialPart_eq_comap_lastMap_of_pullback hG hinv n A T T' g hT hT' hdim hdim' hmult hideal_2
      hbdry hbc s s' c hlastIdeal hsameBoundary
  have hJImpl : (tripleAtLength T s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)).IsAdmissibleImpl :=
    isAdmissible_nonMonomialTriple hG hT s hcont
  have hskip : orderAtLeastLocus ((lastNonMonomialPart T s).comap c.lastMap) (maxOrderNonMonomial T s) = ∅ →
      Nonempty (SequenceOfBlowupsPullback g s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups
        (extendByNonMonomialPart hinv T (principalizationOfDimLe T A) s).toMarkedSequenceOfBlowups.toSequenceOfBlowups) := by
    intro hempty
    have hL : extendByNonMonomialPart hinv T (principalizationOfDimLe T A) s
        = markedBlowupSequenceDataObjSpec hinv T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s) := rfl
    rw [hL]
    exact nonempty_sequenceOfBlowupsPullback_of_orderAtLeastLocus_empty hG hinv n A B hspec T T' g hT hT' hdim hdim'
      hmult hideal_2 hbdry hbc s s' c hlastIdeal hsameBoundary (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
      hJImpl hempty
  by_cases hcont' : NonMonomialOrderReductionContinues T' s'
  · by_cases heq : maxOrderNonMonomial T' s' = maxOrderNonMonomial T s
    · refine Or.inl ⟨hcont', ?_⟩
      refine nonempty_sequenceOfBlowupsPullback_extendByNonMonomialPart hG hinv n A B hspec T T' g hT hT' hdim
        hdim' hmult hideal_2 hbdry hbc s s' c hlastIdeal hsameBoundary hcont hcont' heq ?_
      intro h h'
      refine iff_of_false ?_ ?_
      · exact markedDataOfSeq_ne_none_of_isMarked s (lastNonMonomialPart T s) (maxOrderNonMonomial T s) _
          (isMarked_seqAtEnd_lastNonMonomialPart hG hspec hT hdim s hcont)
      · have hmkU := isMarked_seqAtEnd_lastNonMonomialPart hG hspec hT' hdim' s' hcont'
        rw [hNM, heq] at hmkU
        exact markedDataOfSeq_ne_none_of_isMarked s' ((lastNonMonomialPart T s).comap c.lastMap) (maxOrderNonMonomial T s) _
          hmkU
    · refine Or.inr (hskip ?_)
      exact orderAtLeastLocus_comap_lastNonMonomialPart_eq_empty_of_lt hG hinv n A T T' g hT hT'
        hdim hdim' hmult hideal_2 hbdry hbc s s' c hlastIdeal hsameBoundary (lt_of_le_of_ne hle heq)
  · refine Or.inr (hskip ?_)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact orderAtLeastLocus_comap_lastNonMonomialPart_eq_empty_of_lt hG hinv n A T T' g hT hT'
        hdim hdim' hmult hideal_2 hbdry hbc s s' c hlastIdeal hsameBoundary hlt
    · have h1 : T'.mult ≤ maxOrderNonMonomial T' s' := by
        rw [hmult, heq]
        exact ((nonMonomialOrderReductionContinues_iff T s).1 hcont).1
      have h2 : ¬ (orderAtLeastLocus (lastNonMonomialPart T' s') (maxOrderNonMonomial T' s')).Nonempty := fun hx =>
        hcont' ((nonMonomialOrderReductionContinues_iff T' s').2 ⟨h1, hx⟩)
      have h3 := Set.not_nonempty_iff_eq_empty.mp h2
      rw [hNM, heq] at h3
      exact h3

theorem nonMonomialOrderReductionIter_exists_sequenceOfBlowupsPullback (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u})
    (n : ℕ) (A B : PrincipalizationAssignment.{u}) (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    (T T' : MarkedIdealWithBoundary.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.IsAdmissibleImpl) (hT' : T'.IsAdmissibleImpl) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal_2 : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedIdealWithBoundary.SameNontrivialBoundary T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeCompatible hinv A n T g T'.base T'.objSpec) (f : ℕ) :
    ∃ (f' : ℕ) (c : SequenceOfBlowupsPullback g
        (nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A) f').toMarkedSequenceOfBlowups.toSequenceOfBlowups
        (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f).toMarkedSequenceOfBlowups.toSequenceOfBlowups),
      (nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A) f').ideal
          (nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A) f').length =
        ((nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f).ideal
          (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f).length).comap c.lastMap ∧
      MarkedIdealWithBoundary.SameNontrivialBoundary
        ((nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A) f').boundary
          (nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A) f').length)
        (((nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f).boundary
          (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f).length).map fun D => D.comap c.lastMap) := by
  classical
  have key : ∀ j : ℕ, ∃ f' : ℕ, Nonempty (SequenceOfBlowupsPullback g
      (nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A) f').toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) j).toMarkedSequenceOfBlowups.toSequenceOfBlowups) := by
    intro j
    induction j with
    | zero =>
        exact ⟨0, nonempty_sequenceOfBlowupsPullback_of_length_eq_zero g hbc.flat _ _
          (length_nonMonomialOrderReductionIter_zero hinv T (principalizationOfDimLe T A))
          (length_nonMonomialOrderReductionIter_zero hinv T' (principalizationOfDimLe T' A))⟩
    | succ j ih =>
        obtain ⟨f', hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : NonMonomialOrderReductionContinues T (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) j)
        · rcases extendByNonMonomialPart_sequenceOfBlowupsPullback_cases hG hinv n A B hspec T T' g hT hT' hdim hdim' hmult
            hideal_2 hbdry hbc (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) j)
            (nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A) f') c hcont with ⟨hcont', hcmp⟩ | hcmp
          · refine ⟨f' + 1, ?_⟩
            rw [nonMonomialOrderReductionIter_succ_of_continues hinv T (principalizationOfDimLe T A) j hcont,
              nonMonomialOrderReductionIter_succ_of_continues hinv T' (principalizationOfDimLe T' A) f' hcont']
            exact hcmp
          · refine ⟨f', ?_⟩
            rw [nonMonomialOrderReductionIter_succ_of_continues hinv T (principalizationOfDimLe T A) j hcont]
            exact hcmp
        · refine ⟨f', ?_⟩
          rw [nonMonomialOrderReductionIter_succ_of_not_continues hinv T (principalizationOfDimLe T A) j hcont]
          exact ⟨c⟩
  obtain ⟨f', hc⟩ := key f
  obtain ⟨c⟩ := hc
  refine ⟨f', c, ?_⟩
  exact lastIdeal_and_boundary_comap_of_flat (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f)
    (nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A) f') hmult c hbc.flat hideal_2 hbdry
    (isNoetherian_schemeAt_of_isAdmissible T hT (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f))
    (isNoetherian_schemeAt_of_isAdmissible T' hT' (nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A) f'))

private theorem lastIdeal_and_boundary_comap_of_isAdmissible (T T' : MarkedIdealWithBoundary.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.IsAdmissibleImpl) (hT' : T'.IsAdmissibleImpl) (hflatImpl : AlgebraicGeometry.Flat g)
    (hmult : T'.mult = T.mult) (hideal_2 : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedIdealWithBoundary.SameNontrivialBoundary T'.boundary (T.boundary.map fun D => D.comap g))
    (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.objSpec T'.ideal T'.mult T'.boundary)
    (c : SequenceOfBlowupsPullback g s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups) :
    s'.ideal s'.length = (s.ideal s.length).comap c.lastMap ∧
      MarkedIdealWithBoundary.SameNontrivialBoundary (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.lastMap) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    have h := MarkedSequenceOfBlowups.isNoetherian_schemeAt effectiveCartierSupportContainsNoComponent hT s.toMarkedSequenceOfBlowups i
      (by rw [MarkedBlowupSequenceData.toMarkedSequence_length]; exact hi)
    rwa [MarkedBlowupSequenceData.toMarkedSequence_schemeAt] at h
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    have h := MarkedSequenceOfBlowups.isNoetherian_schemeAt effectiveCartierSupportContainsNoComponent hT' s'.toMarkedSequenceOfBlowups j
      (by rw [MarkedBlowupSequenceData.toMarkedSequence_length]; exact hj)
    rwa [MarkedBlowupSequenceData.toMarkedSequence_schemeAt] at h
  exact lastIdeal_and_boundary_comap_of_flat s s' hmult c hflatImpl hideal_2 hbdry hN hN'

private theorem markedDataOfSeq_companionIdeal_ne_none (hG : PrincipalizationGeometryHypotheses.{u}) (T : MarkedIdealWithBoundary.{u})
    (hT : T.IsAdmissibleImpl) (A : PrincipalizationAssignment.{u})
    (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (hcont : CompanionIdealReductionContinues T s) (K : (s.obj s.length).IdealSheafData) (ν : ℕ)
    (hK : companionIdeal T s = K) (hν : T.mult * maxOrderNonMonomialOnOrderLocus T s = ν)
    (h : (tripleAtLength T s K ν).dim ≤ T.dim) :
    ¬ (markedDataOfSeq s K ν (principalizationOfDimLe T A (tripleAtLength T s K ν) h) = none) := by
  subst hK
  subst hν
  exact markedDataOfSeq_ne_none_of_isMarked s (companionIdeal T s) (T.mult * maxOrderNonMonomialOnOrderLocus T s)
    (principalizationOfDimLe T A (tripleAtLength T s (companionIdeal T s) (T.mult * maxOrderNonMonomialOnOrderLocus T s)) h)
    (isMarked_seqAtEnd_companionIdeal hG hT A s hcont)

private theorem nonempty_sequenceOfBlowupsPullback_nonMonomialOrderReduction (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u})
    (n : ℕ) (A B : PrincipalizationAssignment.{u}) (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    (T T' : MarkedIdealWithBoundary.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.IsAdmissibleImpl) (hT' : T'.IsAdmissibleImpl) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal_2 : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedIdealWithBoundary.SameNontrivialBoundary T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeCompatible hinv A n T g T'.base T'.objSpec) :
    Nonempty (SequenceOfBlowupsPullback g
      (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)).toMarkedSequenceOfBlowups.toSequenceOfBlowups) := by
  obtain ⟨f₁, c, hI, hB⟩ := nonMonomialOrderReductionIter_exists_sequenceOfBlowupsPullback hG hinv n A B hspec T T' g hT
    hT' hdim hdim' hmult hideal_2 hbdry hbc (maxOrder (nonMonomialPart T.boundary T.ideal) + 1)
  have hlowImpl : nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A)
      (maxOrder (nonMonomialPart T.boundary T.ideal) + 1) = nonMonomialOrderReduction hinv T (principalizationOfDimLe T A) :=
    (nonMonomialOrderReduction_eq hinv T (principalizationOfDimLe T A)).symm
  have hncT : ¬ NonMonomialOrderReductionContinues T (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A)
      (maxOrder (nonMonomialPart T.boundary T.ideal) + 1)) := by
    rw [hlowImpl]
    exact not_nonMonomialOrderReductionContinues_nonMonomialOrderReduction hG hinv hspec hT hdim
  have hncT' : ¬ NonMonomialOrderReductionContinues T' (nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A) f₁) := by
    intro hc
    exact hncT (nonMonomialOrderReductionContinues_of_pullback hG hinv n A T T' g hT hT' hdim hdim' hmult hideal_2
      hbdry hbc
      (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) (maxOrder (nonMonomialPart T.boundary T.ideal) + 1))
      (nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A) f₁) c hI hB hc)
  have h1 : nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A)
      (max f₁ (maxOrder (nonMonomialPart T'.boundary T'.ideal) + 1))
      = nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A) f₁ :=
    nonMonomialOrderReductionIter_eq_of_not_continues hinv T' (principalizationOfDimLe T' A) f₁ hncT'
      (max f₁ (maxOrder (nonMonomialPart T'.boundary T'.ideal) + 1)) (le_max_left _ _)
  have h2 : nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A)
      (max f₁ (maxOrder (nonMonomialPart T'.boundary T'.ideal) + 1))
      = nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A) :=
    nonMonomialOrderReductionIter_eq_of_maxOrder_lt hG hinv hspec hT' hdim'
      (max f₁ (maxOrder (nonMonomialPart T'.boundary T'.ideal) + 1)) (le_max_right _ _)
  have hupImpl : nonMonomialOrderReductionIter hinv T' (principalizationOfDimLe T' A) f₁ = nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A) :=
    h1.symm.trans h2
  refine ⟨?_⟩
  rw [← hupImpl, ← hlowImpl]
  exact c

theorem companionIdealReductionIter_exists_sequenceOfBlowupsPullback (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u})
    (n : ℕ) (A B : PrincipalizationAssignment.{u}) (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    (T T' : MarkedIdealWithBoundary.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.IsAdmissibleImpl) (hT' : T'.IsAdmissibleImpl) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal_2 : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedIdealWithBoundary.SameNontrivialBoundary T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeCompatible hinv A n T g T'.base T'.objSpec) (f : ℕ) :
    ∃ (f' : ℕ) (c : SequenceOfBlowupsPullback g
        (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A))
          f').toMarkedSequenceOfBlowups.toSequenceOfBlowups
        (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A))
          f).toMarkedSequenceOfBlowups.toSequenceOfBlowups),
      (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f').ideal
          (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f').length =
        ((companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) f).ideal
          (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) f).length).comap
            c.lastMap ∧
      MarkedIdealWithBoundary.SameNontrivialBoundary
        ((companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f').boundary
          (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f').length)
        (((companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) f).boundary
          (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) f).length).map
            fun D => D.comap c.lastMap) := by
  have hflatImpl : AlgebraicGeometry.Flat g := hbc.flat
  have key : ∀ m : ℕ, ∃ f' : ℕ, Nonempty (SequenceOfBlowupsPullback g
      (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A))
        f').toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A))
        m).toMarkedSequenceOfBlowups.toSequenceOfBlowups) := by
    intro m
    induction m with
    | zero =>
        exact ⟨0, nonempty_sequenceOfBlowupsPullback_nonMonomialOrderReduction hG hinv n A B hspec T T' g hT hT' hdim hdim' hmult
          hideal_2 hbdry hbc⟩
    | succ m ih =>
        obtain ⟨f₁, hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : CompanionIdealReductionContinues T
            (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m)
        · obtain ⟨hI, hB⟩ := lastIdeal_and_boundary_comap_of_isAdmissible T T' g hT hT' hflatImpl hmult hideal_2 hbdry
            (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m)
            (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f₁) c
          have hstepL := companionIdealReductionIter_succ_of_continues hinv T (principalizationOfDimLe T A)
            (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m hcont
          have hle := maxOrderNonMonomialOnOrderLocus_le_of_pullback hG hinv n A T T' g hT hT' hdim hdim' hmult
            hideal_2 hbdry hbc
            (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m)
            (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f₁) c hI hB
          rcases hle.lt_or_eq with hlt | heq
          · have hJImpl := companionTriple_isAdmissible hG hT
              (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m) hcont
            have hempty := orderAtLeastLocus_comap_companionIdeal_eq_empty_of_lt hG hinv n A
              T T' g hT hT' hdim hdim' hmult hideal_2 hbdry hbc
              (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m)
              (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f₁) c hI hB
              hlt
            refine ⟨f₁, ?_⟩
            rw [hstepL]
            exact nonempty_sequenceOfBlowupsPullback_of_orderAtLeastLocus_empty hG hinv n A B hspec T T' g hT hT'
              hdim hdim' hmult hideal_2 hbdry hbc
              (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m)
              (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f₁) c hI hB
              (companionIdeal T
                (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m))
              (T.mult * maxOrderNonMonomialOnOrderLocus T
                (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m)) hJImpl hempty
          · have hcont1 : (1 : ℕ) ≤ maxOrderNonMonomialOnOrderLocus T
                (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m) := hcont
            have hcont' : CompanionIdealReductionContinues T'
                (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f₁) := by
              show (1 : ℕ) ≤ maxOrderNonMonomialOnOrderLocus T'
                (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f₁)
              exact le_trans hcont1 heq.ge
            have hidImpl_2 := companionIdeal_eq_comap_lastMap_of_pullback hG hinv n A T T' g hT hT' hdim
              hdim' hmult hideal_2 hbdry hbc
              (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m)
              (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f₁) c hI hB
              heq
            have hmu' : T'.mult * maxOrderNonMonomialOnOrderLocus T'
                (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f₁)
                = T.mult * maxOrderNonMonomialOnOrderLocus T
                  (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m) := by
              rw [hmult, heq]
            refine ⟨f₁ + 1, ?_⟩
            rw [hstepL, companionIdealReductionIter_succ_of_continues hinv T' (principalizationOfDimLe T' A)
              (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f₁ hcont']
            refine nonempty_sequenceOfBlowupsPullback_extendByCompanionIdeal hG hinv n A B hspec T T' g hT hT'
              hdim hdim' hmult hideal_2 hbdry hbc
              (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m)
              (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f₁) c hI hB
              hcont hcont' heq ?_
            intro h h'
            refine iff_of_false ?_ ?_
            · exact markedDataOfSeq_companionIdeal_ne_none hG T hT A
                (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m) hcont
                (companionIdeal T
                  (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m))
                (T.mult * maxOrderNonMonomialOnOrderLocus T
                  (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m))
                rfl rfl h
            · exact markedDataOfSeq_companionIdeal_ne_none hG T' hT' A
                (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f₁) hcont'
                ((companionIdeal T
                  (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m)).comap
                    c.lastMap)
                (T.mult * maxOrderNonMonomialOnOrderLocus T
                  (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m))
                hidImpl_2 hmu' h'
        · refine ⟨f₁, ?_⟩
          rw [companionIdealReductionIter_succ_of_not_continues hinv T (principalizationOfDimLe T A)
            (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) m hcont]
          exact ⟨c⟩
  obtain ⟨f', hn⟩ := key f
  obtain ⟨c⟩ := hn
  exact ⟨f', c, lastIdeal_and_boundary_comap_of_isAdmissible T T' g hT hT' hflatImpl hmult hideal_2 hbdry
    (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) f)
    (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f') c⟩

private theorem projectionToBase_mem_orderAtLeastLocus_2 (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u})
    (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissibleImpl) (σ : T.SequenceOfBlowups_2)
    (j : ℕ) (hj : j ≤ σ.toSequenceOfBlowups.length) (z : ↥(σ.toSequenceOfBlowups.schemeAt j))
    (hz : z ∈ orderAtLeastLocus (σ.ideal j) T.mult) :
    (σ.toSequenceOfBlowups.objSpec j).base z ∈ orderAtLeastLocus T.ideal T.mult := by
  have hvalImpl : ∀ l ≤ σ.toSequenceOfBlowups.length, (T.existsLogCard σ l).IsAdmissibleImpl := by
    intro l hl
    exact hG.monomialInputs.level_valid T hT σ l hl
  have hsub := MarkedSequenceOfBlowups.orderAtLeastLocus_subset_preimage_transitionMap
    (orderAtComapOffExceptionalLocus_of_monomialGeometryHypotheses hG.monomialInputs)
    T σ hvalImpl T.mult le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.toSequenceOfBlowups.transitionMapImpl (Nat.zero_le j)).base z ∈ orderAtLeastLocus (σ.ideal 0) T.mult := hsub hz
  rw [σ.ideal_zero, hinv.orderAtLeastLocusEqBase σ.toSequenceOfBlowups.isoZero T.ideal T.mult] at h0
  have hcomp : (σ.toSequenceOfBlowups.objSpec j).base z
      = (σ.toSequenceOfBlowups.isoZero.hom).base ((σ.toSequenceOfBlowups.transitionMapImpl (Nat.zero_le j)).base z) := by
    rw [SequenceOfBlowups.projectionToBase_def]
    simp
  rw [hcomp]
  exact h0

private theorem nonempty_sequenceOfBlowupsPullback_of_center_not_mem_range {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hflatImpl : AlgebraicGeometry.Flat g) (sD : SequenceOfBlowups X) (sU : SequenceOfBlowups Y)
    (hU : sU.length = 0)
    (hmiss_2 : ∀ i : ℕ, i < sD.length → ∀ z : ↥(sD.schemeAt i), z ∈ (sD.center i).support →
      ∀ y : ↥Y, g.base y ≠ (sD.objSpec i).base z) :
    Nonempty (SequenceOfBlowupsPullback g sU sD) := by
  have := hflatImpl
  refine ⟨SequenceOfBlowupsPullback.ofBlowupDataOfSeq (SequenceOfBlowupsPullback.ofCentersMissImage g (BlowupSequenceData.ofSequenceOfBlowups sD) ?_
    (BlowupSequenceData.ofSequenceOfBlowups sU) ?_)⟩
  · intro i hi z hz y
    rw [BlowupSequenceData.ofSequenceOfBlowups_length sD] at hi
    have hproj : (BlowupSequenceData.ofSequenceOfBlowups sD).proj i = sD.objSpec i :=
      (BlowupSequenceData.toSequenceOfBlowups_projectionToBase (BlowupSequenceData.ofSequenceOfBlowups sD) i).symm.trans
        (BlowupSequenceData.projectionToBase_toSequenceOfBlowups_ofSequenceOfBlowups sD i)
    rw [hproj]
    exact hmiss_2 i hi z hz y
  · exact (BlowupSequenceData.ofSequenceOfBlowups_length sU).trans hU

private theorem exists_sequenceOfBlowupsPullback_congr {T T' : MarkedIdealWithBoundary.{u}} (g : T'.scheme ⟶ T.scheme)
    (S₁ S₂ : MarkedBlowupSequenceData T'.objSpec T'.ideal T'.mult T'.boundary)
    (R₁ R₂ : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (hS : S₁ = S₂) (hR : R₁ = R₂)
    (hex : ∃ c : SequenceOfBlowupsPullback g S₁.toMarkedSequenceOfBlowups.toSequenceOfBlowups R₁.toMarkedSequenceOfBlowups.toSequenceOfBlowups,
      S₁.ideal S₁.length = (R₁.ideal R₁.length).comap c.lastMap ∧
      MarkedIdealWithBoundary.SameNontrivialBoundary (S₁.boundary S₁.length)
        ((R₁.boundary R₁.length).map fun D => D.comap c.lastMap)) :
    ∃ c : SequenceOfBlowupsPullback g S₂.toMarkedSequenceOfBlowups.toSequenceOfBlowups R₂.toMarkedSequenceOfBlowups.toSequenceOfBlowups,
      S₂.ideal S₂.length = (R₂.ideal R₂.length).comap c.lastMap ∧
      MarkedIdealWithBoundary.SameNontrivialBoundary (S₂.boundary S₂.length)
        ((R₂.boundary R₂.length).map fun D => D.comap c.lastMap) := by
  subst hS
  subst hR
  exact hex

private theorem isLocallyMonomialTriple_tripleAtLength_congr (T : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : MonomialCenter.IsLocallyMonomialTriple (tripleAtLength T s J μ)) :
    MonomialCenter.IsLocallyMonomialTriple (tripleAtLength T s K ν) := by
  subst hJK
  subst hμν
  exact h

private theorem isPullbackBlowupSequence_monomialPrincipalization_congr (hinv : ComapIsoInvariance.{u})
    (T T' : MarkedIdealWithBoundary.{u})
    (S : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (S' : MarkedBlowupSequenceData T'.objSpec T'.ideal T'.mult T'.boundary)
    (f : S'.obj S'.length ⟶ S.obj S.length)
    (J : (S.obj S.length).IdealSheafData) (μ : ℕ)
    (K₁ K₂ : (S'.obj S'.length).IdealSheafData) (ν₁ ν₂ : ℕ)
    (hK : K₁ = K₂) (hν : ν₁ = ν₂)
    (h : IsPullbackBlowupSequence f (monomialPrincipalization hinv (tripleAtLength T' S' K₁ ν₁)).toSequenceOfBlowups
      (monomialPrincipalization hinv (tripleAtLength T S J μ)).toSequenceOfBlowups) :
    IsPullbackBlowupSequence f (monomialPrincipalization hinv (tripleAtLength T' S' K₂ ν₂)).toSequenceOfBlowups
      (monomialPrincipalization hinv (tripleAtLength T S J μ)).toSequenceOfBlowups := by
  subst hK
  subst hν
  exact h

private theorem isPullbackSequenceOfBlowups_monomial_of_pullback (hinv : ComapIsoInvariance.{u})
    (hmgImpl : MonomialGeometryHypotheses.{u})
    (n : ℕ) (A : PrincipalizationAssignment.{u}) (T T' : MarkedIdealWithBoundary.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.IsAdmissibleImpl) (hbc : BaseChangeCompatible hinv A n T g T'.base T'.objSpec)
    (S : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (S' : MarkedBlowupSequenceData T'.objSpec T'.ideal T'.mult T'.boundary)
    (c : SequenceOfBlowupsPullback g S'.toMarkedSequenceOfBlowups.toSequenceOfBlowups S.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
    (hmult : T'.mult = T.mult)
    (hidealLastComap : S'.ideal S'.length = (S.ideal S.length).comap c.lastMap)
    (hlastBoundary : MarkedIdealWithBoundary.SameNontrivialBoundary (S'.boundary S'.length)
      ((S.boundary S.length).map fun D => D.comap c.lastMap))
    (hmonLow : MonomialCenter.IsLocallyMonomialTriple (tripleAtLength T S (S.ideal S.length) T.mult))
    (hmonUp : MonomialCenter.IsLocallyMonomialTriple
      (tripleAtLength T' S' (S'.ideal S'.length) T'.mult)) :
    IsPullbackBlowupSequence c.lastMap
      (monomialPrincipalization hinv (tripleAtLength T' S' (S'.ideal S'.length) T'.mult)).toSequenceOfBlowups
      (monomialPrincipalization hinv (tripleAtLength T S (S.ideal S.length) T.mult)).toSequenceOfBlowups := by
  have hdimS := MonomialGeometryHypotheses.krullDimSucc_schemeAt_length_le_dim hmgImpl T hT S
  have hvalS := MonomialGeometryHypotheses.isAdmissible_tripleAtLength hmgImpl T hT S
  have hmonUp' : MonomialCenter.IsLocallyMonomialTriple
      (tripleAtLength T' S' ((S.ideal S.length).comap c.lastMap) T.mult) :=
    isLocallyMonomialTriple_tripleAtLength_congr T' S' (S'.ideal S'.length)
      ((S.ideal S.length).comap c.lastMap) T'.mult T.mult hidealLastComap hmult hmonUp
  have hmainImpl := hbc.monomialBody (SequenceOfBlowupsPullback.toMarkedPullbackSquare g S S' c hdimS hvalS) hmonLow
    (S'.boundary S'.length) hlastBoundary.symm hmonUp'
  exact isPullbackBlowupSequence_monomialPrincipalization_congr hinv T T' S S' c.lastMap (S.ideal S.length)
    T.mult ((S.ideal S.length).comap c.lastMap) (S'.ideal S'.length) T.mult T'.mult hidealLastComap.symm
    hmult.symm hmainImpl

private theorem orderReductionSeq_isPullbackBlowupSequence_of_comap (hG : PrincipalizationGeometryHypotheses.{u})
    (hinv : ComapIsoInvariance.{u}) (n : ℕ)
    (A B : PrincipalizationAssignment.{u}) (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    (T T' : MarkedIdealWithBoundary.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.IsAdmissibleImpl) (hT' : T'.IsAdmissibleImpl) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal_2 : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedIdealWithBoundary.SameNontrivialBoundary T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeCompatible hinv A n T g T'.base T'.objSpec) :
    IsPullbackBlowupSequence g (orderReductionSeq hinv T' (principalizationOfDimLe T' A)).toSequenceOfBlowups
      (orderReductionSeq hinv T (principalizationOfDimLe T A)).toSequenceOfBlowups := by
  classical
  by_cases hemp : orderAtLeastLocus T'.ideal T'.mult = ∅
  · have hU : (orderReductionSeq hinv T' (principalizationOfDimLe T' A)).toSequenceOfBlowups.length = 0 :=
      orderReductionSeq_length_eq_zero_of_orderAtLeastLocus_empty hinv T' A hemp
    have hmiss_2 : ∀ i : ℕ, i < (orderReductionSeq hinv T (principalizationOfDimLe T A)).toSequenceOfBlowups.length →
        ∀ z : ↥((orderReductionSeq hinv T (principalizationOfDimLe T A)).toSequenceOfBlowups.schemeAt i),
          z ∈ ((orderReductionSeq hinv T (principalizationOfDimLe T A)).toSequenceOfBlowups.center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((orderReductionSeq hinv T (principalizationOfDimLe T A)).toSequenceOfBlowups.objSpec i).base z := by
      intro i hi z hz y hcon
      have hz' : z ∈ orderAtLeastLocus ((orderReductionSeq hinv T (principalizationOfDimLe T A)).ideal i) T.mult :=
        (orderReductionSeq hinv T (principalizationOfDimLe T A)).center_order i hi hz
      have hkeyImpl := projectionToBase_mem_orderAtLeastLocus_2 hG hinv T hT (orderReductionSeq hinv T (principalizationOfDimLe T A)) i
        (le_of_lt hi) z hz'
      rw [← hcon] at hkeyImpl
      have hordy := orderAt_comap_of_baseChangeCompatible hinv A n T hT g T'.base T'.objSpec hbc T.ideal y
      have hmem : y ∈ orderAtLeastLocus T'.ideal T'.mult := by
        rw [mem_orderAtLeastLocus_iff, hideal_2, hmult, hordy]
        exact (mem_orderAtLeastLocus_iff T.ideal T.mult (g.base y)).1 hkeyImpl
      rw [hemp] at hmem
      simp only [Set.mem_empty_iff_false] at hmem
    obtain ⟨cc⟩ := nonempty_sequenceOfBlowupsPullback_of_center_not_mem_range g hbc.flat
      (orderReductionSeq hinv T (principalizationOfDimLe T A)).toSequenceOfBlowups
      (orderReductionSeq hinv T' (principalizationOfDimLe T' A)).toSequenceOfBlowups hU hmiss_2
    exact cc.isPullbackSequenceOfBlowups
  · have hOrderAtLeastLocusEqNonemptyIffNe : (orderAtLeastLocus T'.ideal T'.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hemp
    have hTne : (orderAtLeastLocus T.ideal T.mult).Nonempty := by
      rcases Set.eq_empty_or_nonempty (orderAtLeastLocus T.ideal T.mult) with h | h
      · exfalso
        apply hemp
        rw [hideal_2, hmult]
        exact orderAtLeastLocus_comap_eq_empty_of_baseChangeCompatible hinv A n T hT g T'.base T'.objSpec hbc h
      · exact h
    obtain ⟨f', hc⟩ := companionIdealReductionIter_exists_sequenceOfBlowupsPullback hG hinv n A B hspec T T' g hT hT'
      hdim hdim' hmult hideal_2 hbdry hbc (maxOrderNonMonomialOnOrderLocus T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) + 1)
    have hlowStop : ¬ CompanionIdealReductionContinues T
        (companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A))
          (maxOrderNonMonomialOnOrderLocus T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) + 1)) := by
      rw [← companionIdealReduction_eq hinv T (principalizationOfDimLe T A)]
      exact not_companionIdealReductionContinues_companionIdealReduction hG hinv hspec hT hdim
    have hupStop : ¬ CompanionIdealReductionContinues T'
        (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f') := by
      obtain ⟨c0, h1, h2⟩ := hc
      intro hcont
      exact hlowStop (companionIdealReductionContinues_of_pullback hG hinv n A T T' g hT hT' hdim hdim' hmult
        hideal_2 hbdry hbc _ _ c0 h1 h2 hcont)
    have hstop' : ¬ CompanionIdealReductionContinues T'
        (companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A))
          (maxOrderNonMonomialOnOrderLocus T' (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) + 1)) := by
      rw [← companionIdealReduction_eq hinv T' (principalizationOfDimLe T' A)]
      exact not_companionIdealReductionContinues_companionIdealReduction hG hinv hspec hT' hdim'
    have hupEq : companionIdealReductionIter hinv T' (principalizationOfDimLe T' A) (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f'
        = companionIdealReduction hinv T' (principalizationOfDimLe T' A) := by
      rw [companionIdealReduction_eq hinv T' (principalizationOfDimLe T' A)]
      rcases le_total f' (maxOrderNonMonomialOnOrderLocus T' (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) + 1) with h | h
      · exact (companionIdealReductionIter_eq_of_not_continues hinv T' (principalizationOfDimLe T' A)
          (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) f' hupStop _ h).symm
      · exact companionIdealReductionIter_eq_of_not_continues hinv T' (principalizationOfDimLe T' A)
          (nonMonomialOrderReduction hinv T' (principalizationOfDimLe T' A)) _ hstop' f' h
    obtain ⟨c, hidealLastComap, hlastBoundary⟩ := exists_sequenceOfBlowupsPullback_congr g _ _ _ _ hupEq
      (companionIdealReduction_eq hinv T (principalizationOfDimLe T A)).symm hc
    have hmonLow : MonomialCenter.IsLocallyMonomialTriple
        (tripleAtLength T (companionIdealReduction hinv T (principalizationOfDimLe T A))
          ((companionIdealReduction hinv T (principalizationOfDimLe T A)).ideal (companionIdealReduction hinv T (principalizationOfDimLe T A)).length) T.mult) :=
      isLocallyMonomialTriple_tripleAtLength_companionIdealReduction hG hinv hspec hT hdim
    have hmonUp : MonomialCenter.IsLocallyMonomialTriple
        (tripleAtLength T' (companionIdealReduction hinv T' (principalizationOfDimLe T' A))
          ((companionIdealReduction hinv T' (principalizationOfDimLe T' A)).ideal
            (companionIdealReduction hinv T' (principalizationOfDimLe T' A)).length) T'.mult) :=
      isLocallyMonomialTriple_tripleAtLength_companionIdealReduction hG hinv hspec hT' hdim'
    have hIP := isPullbackSequenceOfBlowups_monomial_of_pullback hinv hG.monomialInputs n A
      T T' g hT hbc (companionIdealReduction hinv T (principalizationOfDimLe T A)) (companionIdealReduction hinv T' (principalizationOfDimLe T' A)) c hmult
      hidealLastComap hlastBoundary hmonLow hmonUp
    obtain ⟨cc⟩ := hIP.nonempty_sequenceOfBlowupsPullback
    rw [orderReductionSeq_eq_of_nonempty hinv T (principalizationOfDimLe T A) hTne, orderReductionSeq_eq_of_nonempty hinv T' (principalizationOfDimLe T' A) hOrderAtLeastLocusEqNonemptyIffNe,
      orderReductionData_eq_append hinv T A, orderReductionData_eq_append hinv T' A]
    exact isPullbackBlowupSequence_append_of_two_fields g (companionIdealReduction hinv T (principalizationOfDimLe T A)) (orderReductionMonomialSequence hinv T A)
      (companionIdealReduction hinv T' (principalizationOfDimLe T' A)) (orderReductionMonomialSequence hinv T' A) hinv c
      (SequenceOfBlowupsPullback.toDataImpl cc)

theorem orderReductionSeq_isPullbackBlowupSequence_mk (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u}) (n : ℕ)
    (A B : PrincipalizationAssignment.{u}) (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissibleImpl) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary E' (T.boundary.map fun D => D.comap g))
    (hT' : (MarkedIdealWithBoundary.mk k' Y q (T.ideal.comap g) T.mult E').IsAdmissibleImpl)
    (hdim' : (MarkedIdealWithBoundary.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n)
    (hbc : BaseChangeCompatible hinv A n T g k' q) :
    IsPullbackBlowupSequence g
      (orderReductionSeq hinv (MarkedIdealWithBoundary.mk k' Y q (T.ideal.comap g) T.mult E')
        (principalizationOfDimLe (MarkedIdealWithBoundary.mk k' Y q (T.ideal.comap g) T.mult E') A)).toSequenceOfBlowups
      (orderReductionSeq hinv T (principalizationOfDimLe T A)).toSequenceOfBlowups :=
  orderReductionSeq_isPullbackBlowupSequence_of_comap hG hinv n A B hspec T
    (MarkedIdealWithBoundary.mk k' Y q (T.ideal.comap g) T.mult E') g hT hT' hdim hdim' rfl rfl hE hbc

theorem orderReductionSeq_isPullbackBlowupSequence_pullbackOverField (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u})
    (n : ℕ) (A B : PrincipalizationAssignment.{u}) (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissibleImpl) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary E' (T.boundary.map fun D => D.comap g))
    (hT' : ((T.pullbackOverField Y k' q g).withBoundary E').IsAdmissibleImpl)
    (hdim' : ((T.pullbackOverField Y k' q g).withBoundary E').dim ≤ n)
    (hbc : BaseChangeCompatible hinv A n T g k' q) :
    IsPullbackBlowupSequence g
      (orderReductionSeq hinv ((T.pullbackOverField Y k' q g).withBoundary E')
        (principalizationOfDimLe ((T.pullbackOverField Y k' q g).withBoundary E') A)).toSequenceOfBlowups
      (orderReductionSeq hinv T (principalizationOfDimLe T A)).toSequenceOfBlowups := by
  have hT2Impl : (MarkedIdealWithBoundary.mk k' Y q (T.ideal.comap g) T.mult E').IsAdmissibleImpl := hT'
  have hdim2 : (MarkedIdealWithBoundary.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n := hdim'
  exact orderReductionSeq_isPullbackBlowupSequence_mk hG hinv n A B hspec T hT hdim k' q g E' hE hT2Impl hdim2 hbc

end FunctorialResolution

end
