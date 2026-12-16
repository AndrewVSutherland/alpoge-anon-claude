import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.ConcatComparisonMap
import R.ResolutionOfSingularities.MonomialPrincipalization.GeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.ImageOrderAtLeastLocusComapSubset
import R.ResolutionOfSingularities.MonomialPrincipalization.NonMonomialPartComapOfSameNontrivialBoundary
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionResolution
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionAlgorithm
import R.ResolutionOfSingularities.MonomialPrincipalization.SequencePrefix
import R.ResolutionOfSingularities.MonomialPrincipalization.NonMonomialOrderReduction
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialFactorTransform
import R.ResolutionOfSingularities.MonomialPrincipalization.CompanionIdealReduction
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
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

theorem SequenceOfBlowups.isomorphic_of_length_eq_zero {X : Scheme.{u}} (B B' : SequenceOfBlowups X)
    (h : B.length = 0) (h' : B'.length = 0) : B.IsomorphicImpl_2 B' := by
  have hl : (BlowupSequenceData.ofSequenceOfBlowups B).length = 0 := by
    rw [BlowupSequenceData.ofSequenceOfBlowups_length]; exact h
  have hl' : (BlowupSequenceData.ofSequenceOfBlowups B').length = 0 := by
    rw [BlowupSequenceData.ofSequenceOfBlowups_length]; exact h'
  have hz : ∀ i : ℕ, i ≤ (BlowupSequenceData.ofSequenceOfBlowups B).length → i = 0 := by
    intro i hi
    rw [hl] at hi
    exact Nat.le_zero.mp hi
  have hrfl1 : ∀ p : (BlowupSequenceData.ofSequenceOfBlowups B).obj 0 = (BlowupSequenceData.ofSequenceOfBlowups B).obj 0,
      eqToIso p = Iso.refl ((BlowupSequenceData.ofSequenceOfBlowups B).obj 0) := fun _ => rfl
  have hrfl2 : ∀ p : (BlowupSequenceData.ofSequenceOfBlowups B').obj 0 = (BlowupSequenceData.ofSequenceOfBlowups B').obj 0,
      eqToIso p = Iso.refl ((BlowupSequenceData.ofSequenceOfBlowups B').obj 0) := fun _ => rfl
  have key : (BlowupSequenceData.ofSequenceOfBlowups B).toSequenceOfBlowupsAux.IsomorphicImpl_2 (BlowupSequenceData.ofSequenceOfBlowups B').toSequenceOfBlowupsAux := by
    refine BlowupSequenceData.toSequenceOfBlowups_isomorphic_of_iso (BlowupSequenceData.ofSequenceOfBlowups B) (BlowupSequenceData.ofSequenceOfBlowups B')
      (by rw [hl, hl'])
      (fun i hi => eqToIso (congrArg (BlowupSequenceData.ofSequenceOfBlowups B).obj (hz i hi)) ≪≫
        (BlowupSequenceData.ofSequenceOfBlowups B).isoZero ≪≫ (BlowupSequenceData.ofSequenceOfBlowups B').isoZero.symm ≪≫
          eqToIso (congrArg (BlowupSequenceData.ofSequenceOfBlowups B').obj (hz i hi).symm)) ?_ ?_ ?_
    · simp only [hrfl1, hrfl2, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Category.assoc,
        Category.id_comp, Category.comp_id, Iso.inv_hom_id]
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
  exact ((BlowupSequenceData.ofSequenceOfBlowups_toSequenceOfBlowups_isomorphic B).symm.trans key).trans (BlowupSequenceData.ofSequenceOfBlowups_toSequenceOfBlowups_isomorphic B')

theorem MarkedBlowupSequenceData.toMarkedSequenceOfBlowups_2 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d d' : MarkedBlowupSequenceData p I m E) (h : d = d') :
    d.toMarkedSequenceOfBlowups.toSequenceOfBlowups.IsomorphicImpl_2 d'.toMarkedSequenceOfBlowups.toSequenceOfBlowups := by
  subst h
  exact SequenceOfBlowups.isomorphic_refl _

theorem principalizationAssignment_mk_isomorphic (f : PrincipalizationAssignment.{u}) (T : MarkedIdealWithBoundary.{u})
    (p : T.scheme ⟶ Spec (CommRingCat.of T.base)) (I : T.scheme.IdealSheafData) (m : ℕ)
    (E : List T.scheme.IdealSheafData) (hp : p = T.objSpec) (hI : I = T.ideal)
    (hm : m = T.mult) (hE : E = T.boundary) :
    (f { base := T.base, instField := T.instField, scheme := T.scheme, objSpec := p,
          ideal := I, mult := m, boundary := E }).toSequenceOfBlowups.IsomorphicImpl_2 (f T).toSequenceOfBlowups := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact SequenceOfBlowups.isomorphic_refl _

theorem MarkedSequenceOfBlowups.monomialFactorEqTop {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : MarkedSequenceOfBlowups p N μ E) (i : ℕ) :
    s.monomialFactor ⊤ μ i = ⊤ := by
  induction i with
  | zero =>
      rw [MarkedSequenceOfBlowups.monomialFactor_zero]
      simp
  | succ n ih =>
      rw [MarkedSequenceOfBlowups.monomialFactor_succ, ih, Nat.sub_self, pow_zero, mul_one]
      simp

private theorem orderAtLeastLocusEqEmpty_2 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E)
    (t : MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : ComapIsoInvariance.{u}) (ht : 0 < t.length)
    (h : orderAtLeastLocus (t.ideal t.length) m = ∅) :
    orderAtLeastLocus ((s.appendImpl t hinv).ideal (s.appendImpl t hinv).length) m = ∅ := by
  have hlen : (s.appendImpl t hinv).length = s.length + t.length :=
    MarkedBlowupSequenceData.append_lengthImpl s t hinv
  rw [hlen, MarkedBlowupSequenceData.append_ideal_length_add_length s t hinv ht]
  exact orderAtLeastLocus_comap_eqToHom_eq_empty _ _ _ h

theorem orderReductionSeq_isomorphic_of_boundary_nil (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u})
    (hmonImpl : MonomialPrincipalizationHypotheses hinv) {n : ℕ} {A B : PrincipalizationAssignment.{u}}
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (hdim : T.dim ≤ n) (hE : T.boundary = [])
    (hordImpl : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) :
    (orderReductionSeq hinv T (principalizationOfDimLe T A)).toSequenceOfBlowups.IsomorphicImpl_2 (A T).toSequenceOfBlowups := by
  by_cases hcs : orderAtLeastLocus T.ideal T.mult = ∅
  · exact SequenceOfBlowups.isomorphic_of_length_eq_zero _ _
      (orderReductionSeq_length_eq_zero_of_orderAtLeastLocus_empty hinv T A hcs)
      (hspec.trivial_of_coSupport_empty T hT hdim hordImpl hcs)
  · obtain ⟨x₁, hx₁⟩ : (orderAtLeastLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have : Nonempty ↥T.scheme := ⟨x₁⟩
    obtain ⟨x₀, hx₀⟩ := exists_orderAt_eq_maxOrder T.ideal hordImpl
    have hmax : maxOrder T.ideal = T.mult := by
      refine le_antisymm ?_ ?_
      · have h := hordImpl x₀
        rw [hx₀] at h
        exact_mod_cast h
      · have h1 : (T.mult : ℕ∞) ≤ orderAt T.ideal x₁ := hx₁
        have h2 := orderAt_le_maxOrder T.ideal hordImpl x₁
        have h3 : (T.mult : ℕ∞) ≤ ((maxOrder T.ideal : ℕ) : ℕ∞) := le_trans h1 h2
        exact_mod_cast h3
    have hJ0Impl : lastNonMonomialPart T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
        = T.ideal :=
      hG.nonMonomialPart_eq_ideal_of_boundary_eq_nil T hT hE
    have hμ0 : maxOrderNonMonomial T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
        = T.mult := by
      have h := congrArg (fun N => maxOrder N) hJ0Impl
      exact h.trans hmax
    have hmem : ((maxOrderNonMonomial T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) : ℕ) : ℕ∞)
        ≤ orderAt (lastNonMonomialPart T
          (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)) x₁ := by
      rw [hμ0, hJ0Impl]
      exact hx₁
    have hcont : NonMonomialOrderReductionContinues T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) :=
      ⟨le_of_eq hμ0.symm, ⟨x₁, hmem⟩⟩
    have hlt := maxOrderNonMonomial_extendByNonMonomialPart_lt hG hinv hspec hT hdim
      (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) hcont
    rw [hμ0] at hlt
    have hnot : ¬ NonMonomialOrderReductionContinues T (extendByNonMonomialPart hinv T (principalizationOfDimLe T A)
        (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : T.mult ≤ maxOrderNonMonomial T (extendByNonMonomialPart hinv T (principalizationOfDimLe T A)
        (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)) := hc.1
      omega
    have hzeroImpl : nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) 0
        = emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary := by
      simp only [nonMonomialOrderReductionIter]
    have hstepc : ∀ j : ℕ, NonMonomialOrderReductionContinues T (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) j) →
        nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) (j + 1)
          = extendByNonMonomialPart hinv T (principalizationOfDimLe T A) (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) j) := by
      intro j hj
      simp only [nonMonomialOrderReductionIter]
      split_ifs with h
      · rfl
      · exact absurd hj h
    have hstepn : ∀ j : ℕ, ¬ NonMonomialOrderReductionContinues T (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) j) →
        nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) (j + 1) = nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) j := by
      intro j hj
      simp only [nonMonomialOrderReductionIter]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have hmonomial : ∀ j : ℕ, nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) (j + 1)
        = extendByNonMonomialPart hinv T (principalizationOfDimLe T A)
            (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) := by
      intro j
      induction j with
      | zero =>
          rw [hstepc 0 (by rw [hzeroImpl]; exact hcont), hzeroImpl]
      | succ j ih =>
          rw [hstepn (j + 1) (by rw [ih]; exact hnot), ih]
    have hnonMonomialEq : nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)
        = extendByNonMonomialPart hinv T (principalizationOfDimLe T A)
            (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) := by
      simp only [nonMonomialOrderReduction]
      exact hmonomial _
    have hconcat := extendByNonMonomialPart_eq_append hG hinv hspec hT hdim
      (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) hcont
    have ht1pos : 0 < (continuationByNonMonomialPart hG hspec hT hdim
        (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) hcont).length := by
      rw [continuationByNonMonomialPart_length hG hspec hT hdim _ hcont]
      exact seqAtEnd_lastNonMonomialPart_length_pos hG hspec hT hdim _ hcont
    have hcong : ∀ (Y : Scheme.{u}) (d : BlowupSequenceData Y) (I₁ I₂ : Y.IdealSheafData) (m₁ m₂ j : ℕ),
        I₁ = I₂ → m₁ = m₂ → d.controlledTransform I₁ m₁ j = d.controlledTransform I₂ m₂ j := by
      intro Y d I₁ I₂ m₁ m₂ j h1 h2
      rw [h1, h2]
    have hcs2 : ∀ (Y : Scheme.{u}) (Jy : Y.IdealSheafData) (m₁ m₂ : ℕ), m₁ = m₂ →
        orderAtLeastLocus Jy m₁ = ∅ → orderAtLeastLocus Jy m₂ = ∅ := by
      intro Y Jy m₁ m₂ h hh
      subst h
      exact hh
    have hTop : (nonMonomialTriple T
        (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)).IsAdmissibleImpl :=
      isAdmissible_nonMonomialTriple hG hT _ hcont
    have hdimLast : (nonMonomialTriple T
        (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)).dim ≤ n :=
      le_trans (tripleAtLength_dim_le hG hT _ _ _) hdim
    have hboundaryLast : (nonMonomialTriple T
        (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)).IsOrderBoundedByMult := by
      rw [MarkedIdealWithBoundary.IsOrderBoundedByMult.eq_def]
      intro x
      exact orderAt_lastNonMonomialPart_le_maxOrderNonMonomial hG hT
        (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) x
    have hresolves : MarkedSequenceOfBlowups.IsResolution
        (A (nonMonomialTriple T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))) :=
      hspec.resolvesImpl _ hTop hdimLast hboundaryLast
    have hfinalImpl : orderAtLeastLocus
        ((A (nonMonomialTriple T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))).ideal
          (A (nonMonomialTriple T
            (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))).length) T.mult = ∅ := by
      have h := (MarkedSequenceOfBlowups.isResolution_iff _).mp hresolves
      rw [MarkedSequenceOfBlowups.lastIdeal_eq] at h
      exact hcs2 _ _ _ _ hμ0 h
    have hidImpl : (continuationByNonMonomialPart hG hspec hT hdim
          (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) hcont).ideal
        (continuationByNonMonomialPart hG hspec hT hdim
          (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) hcont).length
        = (A (nonMonomialTriple T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))).ideal
          (A (nonMonomialTriple T
            (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))).length := by
      have h1 := MarkedBlowupSequenceData.toBlowupSequenceData_controlledTransform_eq
        (MarkedBlowupSequenceData.ofMarkedSequence
          (A (nonMonomialTriple T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))))
        (A (nonMonomialTriple T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))).length
        (le_of_eq (MarkedBlowupSequenceData.ofMarkedSequence_length _).symm)
      have h2 := MarkedBlowupSequenceData.ofMarkedSequence_ideal
        (A (nonMonomialTriple T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)))
        (A (nonMonomialTriple T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))).length
      have h3 := hcong _
        (MarkedBlowupSequenceData.ofMarkedSequence
          (A (nonMonomialTriple T
            (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)))).toBlowupSequenceData
        ((emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary).ideal
          (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary).length)
        (lastNonMonomialPart T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))
        T.mult (maxOrderNonMonomial T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))
        (A (nonMonomialTriple T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))).length
        hJ0Impl.symm hμ0.symm
      exact h3.trans (h1.trans h2)
    have hG1Impl : orderAtLeastLocus ((continuationByNonMonomialPart hG hspec hT hdim
          (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) hcont).ideal
        (continuationByNonMonomialPart hG hspec hT hdim
          (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) hcont).length) T.mult = ∅ := by
      rw [hidImpl]
      exact hfinalImpl
    have hG2Impl : orderAtLeastLocus ((extendByNonMonomialPart hinv T (principalizationOfDimLe T A)
          (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)).ideal
        (extendByNonMonomialPart hinv T (principalizationOfDimLe T A)
          (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)).length) T.mult = ∅ := by
      rw [hconcat]
      exact orderAtLeastLocusEqEmpty_2 _ _ hinv ht1pos hG1Impl
    have hmaxOn : ∀ (Y : Scheme.{u}) (N : Y.IdealSheafData),
        maxOrderOn N (∅ : Set ↥Y) = 0 := by
      intro Y N
      rw [maxOrderOn.eq_def]
      simp
    have hnc2 : ¬ CompanionIdealReductionContinues T (extendByNonMonomialPart hinv T (principalizationOfDimLe T A)
        (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : 1 ≤ maxOrderOn
          (lastNonMonomialPart T (extendByNonMonomialPart hinv T (principalizationOfDimLe T A)
            (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)))
          (orderAtLeastLocus ((extendByNonMonomialPart hinv T (principalizationOfDimLe T A)
            (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)).ideal
            (extendByNonMonomialPart hinv T (principalizationOfDimLe T A)
              (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)).length) T.mult) := hc
      rw [hG2Impl, hmaxOn] at h1
      omega
    have hnc2' : ¬ CompanionIdealReductionContinues T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) := by
      rw [hnonMonomialEq]
      exact hnc2
    have hcompanionStep : ∀ (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) (j : ℕ),
        ¬ CompanionIdealReductionContinues T (companionIdealReductionIter hinv T (principalizationOfDimLe T A) s j) →
        companionIdealReductionIter hinv T (principalizationOfDimLe T A) s (j + 1)
          = companionIdealReductionIter hinv T (principalizationOfDimLe T A) s j := by
      intro s j hj
      simp only [companionIdealReductionIter]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have hp2 : ∀ j : ℕ, companionIdealReductionIter hinv T (principalizationOfDimLe T A) (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) j
        = nonMonomialOrderReduction hinv T (principalizationOfDimLe T A) := by
      intro j
      induction j with
      | zero => simp only [companionIdealReductionIter]
      | succ j ih =>
          rw [hcompanionStep _ j (by rw [ih]; exact hnc2'), ih]
    have hcompanionEq : companionIdealReduction hinv T (principalizationOfDimLe T A) = nonMonomialOrderReduction hinv T (principalizationOfDimLe T A) := by
      simp only [companionIdealReduction]
      exact hp2 _
    have hG3 : orderAtLeastLocus ((companionIdealReduction hinv T (principalizationOfDimLe T A)).ideal
        (companionIdealReduction hinv T (principalizationOfDimLe T A)).length) T.mult = ∅ := by
      rw [hcompanionEq, hnonMonomialEq]
      exact hG2Impl
    have hmonomialLen : (orderReductionMonomialSequence hinv T A).length = 0 := by
      show (MarkedBlowupSequenceData.ofMarkedSequence
        (monomialPrincipalization hinv (orderReductionMonomialTriple hinv T A))).length = 0
      rw [MarkedBlowupSequenceData.ofMarkedSequence_length]
      exact hmonImpl.trivial_of_coSupport_empty _
        (isLocallyMonomialTriple_tripleAtLength_companionIdealReduction hG hinv hspec hT hdim) hG3
    have hAlg : orderReductionSeq hinv T (principalizationOfDimLe T A)
        = (orderReductionData hinv T (principalizationOfDimLe T A)).toMarkedSequenceOfBlowups := by
      unfold orderReductionSeq
      rw [if_neg hcs]
    rw [hAlg]
    have e1 : ((orderReductionData hinv T (principalizationOfDimLe T A)).toMarkedSequenceOfBlowups).toSequenceOfBlowups.IsomorphicImpl_2
        ((companionIdealReduction hinv T (principalizationOfDimLe T A)).toMarkedSequenceOfBlowups).toSequenceOfBlowups := by
      rw [orderReductionData_eq_append hinv T A]
      exact MarkedBlowupSequenceData.append_isomorphic_of_length_eq_zero _ _ hinv hmonomialLen
    have e2 : ((companionIdealReduction hinv T (principalizationOfDimLe T A)).toMarkedSequenceOfBlowups).toSequenceOfBlowups.IsomorphicImpl_2
        ((continuationByNonMonomialPart hG hspec hT hdim
          (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
          hcont).toMarkedSequenceOfBlowups).toSequenceOfBlowups := by
      rw [hcompanionEq, hnonMonomialEq, hconcat]
      exact MarkedBlowupSequenceData.emptyMarkedBlowupSequenceData_append_isomorphic T.objSpec T.ideal T.mult T.boundary _ hinv
    have e3Impl : ((continuationByNonMonomialPart hG hspec hT hdim
          (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
          hcont).toMarkedSequenceOfBlowups).toSequenceOfBlowups.IsomorphicImpl_2
        (A (nonMonomialTriple T
          (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))).toSequenceOfBlowups := by
      simp only [continuationByNonMonomialPart, BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups,
        MarkedBlowupSequenceData.blowupSequenceData_ofMarkedSequence]
      exact BlowupSequenceData.ofSequenceOfBlowups_toSequenceOfBlowups_isomorphic _
    have e4 : (A (nonMonomialTriple T
          (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))).toSequenceOfBlowups.IsomorphicImpl_2
        (A T).toSequenceOfBlowups :=
      principalizationAssignment_mk_isomorphic A T
        ((emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary).proj
          (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary).length ≫ T.objSpec)
        (lastNonMonomialPart T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))
        (maxOrderNonMonomial T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary))
        ((emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary).boundary
          (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary).length)
        (by rw [emptyMarkedBlowupSequenceData_projectionToBase, Category.id_comp]) hJ0Impl hμ0 rfl
    exact e1.trans (e2.trans (e3Impl.trans e4))

end FunctorialResolution

end
