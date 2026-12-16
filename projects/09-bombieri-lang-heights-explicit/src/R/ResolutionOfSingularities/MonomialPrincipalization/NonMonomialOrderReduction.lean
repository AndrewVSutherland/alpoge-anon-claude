import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.ComapSubschemeIso
import R.ResolutionOfSingularities.MonomialPrincipalization.PrincipalizationCertificateClosed
import R.ResolutionOfSingularities.MonomialPrincipalization.GeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.ImageOrderAtLeastLocusComapSubset
import R.ResolutionOfSingularities.MonomialPrincipalization.NonMonomialPartComapOfSameNontrivialBoundary
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionAlgorithm
import R.ResolutionOfSingularities.MonomialPrincipalization.SequencePrefix
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialFactorTransform
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedSchemeWithCenter
import R.ResolutionOfSingularities.MonomialPrincipalization.PrincipalizationCenter
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialSplitting
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MarkedBlowupSequences.OfSingleBlowup
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedSequenceTransforms
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

section Transport

theorem list_map_comap_id (B : Scheme.{u}) (E : List B.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (𝟙 B)) E = E := by
  have h : ∀ D : B.IdealSheafData, D.comap (𝟙 B) = D := fun D => by simp
  induction E with
  | nil => rfl
  | cons D E ih => rw [List.map_cons, h D, ih]

theorem orderAtLeastLocus_comap_eqToHom {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (c : ℕ) :
    orderAtLeastLocus (J.comap (eqToHom h)) c = (eqToHom h).base ⁻¹' orderAtLeastLocus J c := by
  subst h
  simp

theorem isAdmissible_congr {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F)
    (h : (MarkedIdealWithBoundary.mk k A p I m E).IsAdmissibleImpl) :
    (MarkedIdealWithBoundary.mk k A q J n F).IsAdmissibleImpl := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem boundaryFromEqBoundary {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedSequenceOfBlowups p I m E) (i : ℕ) (hi : i ≤ s.length) :
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.boundaryFrom E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      rw [BlowupSequenceData.boundary_zeroImpl]
      exact s.boundary_zero.symm
  | succ i ih =>
      intro hi
      have hlt : i < s.length := hi
      rw [BlowupSequenceData.boundary_succ_2, ih (Nat.le_of_lt hlt)]
      exact (s.boundary_succ i hlt).symm

end Transport

section boundaryInProof_4

abbrev principalizationOfDimLe (T : MarkedIdealWithBoundary.{u}) (A : PrincipalizationAssignment.{u}) :
    (S : MarkedIdealWithBoundary.{u}) → S.dim ≤ T.dim → S.SequenceOfBlowups_2 :=
  fun S _ => A S

private theorem quasiCompact_of_isNoetherian {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.IsNoetherian X) : AlgebraicGeometry.QuasiCompact f := by
  have := h
  infer_instance

private theorem algebraicGeometryLocallyOfFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

theorem isAdmissible_tripleAtLength_2 (principalizationGeometryHypotheses_2 : PrincipalizationGeometryHypotheses.{u}) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) :
    (tripleAtLength T s (s.ideal s.length) T.mult).IsAdmissibleImpl := by
  have hlen : s.length ≤ s.toMarkedSequenceOfBlowups.length :=
    le_of_eq (MarkedBlowupSequenceData.toMarkedSequence_length s).symm
  have hsmImpl : Smooth (s.proj s.length ≫ T.objSpec) := by
    have h := MarkedSequenceOfBlowups.smooth_projectionToSpec effectiveCartierSupportContainsNoComponent hT s.toMarkedSequenceOfBlowups
      s.length hlen
    rwa [MarkedBlowupSequenceData.toMarkedSequence_projectionToSpec] at h
  have hnz : NonzeroOnComponents (s.ideal s.length) := by
    have h := MarkedSequenceOfBlowups.nonzeroOnComponentsIdeal effectiveCartierSupportContainsNoComponent hT
      s.toMarkedSequenceOfBlowups s.length hlen
    rwa [MarkedBlowupSequenceData.toMarkedSequence_ideal] at h
  have hsnc : InStrictNormalCrossingPosition (s.proj s.length ≫ T.objSpec) (s.boundary s.length) := by
    have h := MarkedSequenceOfBlowups.inStrictNormalCrossingPosition effectiveCartierSupportContainsNoComponent hT s.toMarkedSequenceOfBlowups
      s.length hlen
    rwa [MarkedBlowupSequenceData.toMarkedSequence_projectionToSpec, MarkedBlowupSequenceData.toMarkedSequence_boundary] at h
  have hno : AlgebraicGeometry.IsNoetherian (s.obj s.length) := by
    have h := MarkedSequenceOfBlowups.isNoetherian_schemeAt effectiveCartierSupportContainsNoComponent hT s.toMarkedSequenceOfBlowups
      s.length hlen
    rwa [MarkedBlowupSequenceData.toMarkedSequence_schemeAt] at h
  exact ⟨hT.charZero, algebraicGeometryLocallyOfFinite _ hsmImpl, hnz, hT.one_le_mult,
    quasiCompact_of_isNoetherian _ hno, hsmImpl, hsnc⟩

theorem tripleAtLength_dim_le (hG : PrincipalizationGeometryHypotheses.{u}) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (tripleAtLength T s J μ).dim ≤ T.dim := by
  rw [tripleAtLength_dim]
  have hlen : s.length ≤ s.toMarkedSequenceOfBlowups.length :=
    le_of_eq (MarkedBlowupSequenceData.toMarkedSequence_length s).symm
  have h := hG.monomialInputs.level_schemeDim_le T hT s.toMarkedSequenceOfBlowups s.length hlen
  rwa [MarkedBlowupSequenceData.toMarkedSequence_schemeAt] at h

theorem isMonomialSplitting_lastNonMonomialPart (hG : PrincipalizationGeometryHypotheses.{u}) {T : MarkedIdealWithBoundary.{u}}
    (hT : T.IsAdmissibleImpl) (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) :
    IsMonomialSplitting (s.boundary s.length) (s.ideal s.length)
      (monomialPart (s.boundary s.length) (s.ideal s.length)) (lastNonMonomialPart T s) := by
  have h := hG.isMonomialSplitting_monomialPart_nonMonomialPart_2 (tripleAtLength T s (s.ideal s.length) T.mult)
    (isAdmissible_tripleAtLength_2 hG hT s)
  exact h

theorem exists_orderAt_lastNonMonomialPart_le (hG : PrincipalizationGeometryHypotheses.{u}) {T : MarkedIdealWithBoundary.{u}}
    (hT : T.IsAdmissibleImpl) (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) :
    ∃ B : ℕ, ∀ x : ↥(s.obj s.length), orderAt (lastNonMonomialPart T s) x ≤ (B : ℕ∞) := by
  have hvImpl := isAdmissible_tripleAtLength_2 hG hT s
  have hnz : NonzeroOnComponents (s.ideal s.length) := hvImpl.nonzeroOnComponents
  have hsplit := isMonomialSplitting_lastNonMonomialPart hG hT s
  have hnzImpl : NonzeroOnComponents (lastNonMonomialPart T s) :=
    hsplit.nonzeroOnComponents_nonMonomial hnz
  exact hG.monomialInputs.orderAt_bounded (tripleAtLength T s (s.ideal s.length) T.mult) hvImpl
    (lastNonMonomialPart T s) hnzImpl

theorem orderAt_lastNonMonomialPart_le_maxOrderNonMonomial (hG : PrincipalizationGeometryHypotheses.{u}) {T : MarkedIdealWithBoundary.{u}}
    (hT : T.IsAdmissibleImpl) (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (x : ↥(s.obj s.length)) :
    orderAt (lastNonMonomialPart T s) x ≤ ((maxOrderNonMonomial T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := exists_orderAt_lastNonMonomialPart_le hG hT s
  have h : maxOrderNonMonomial T s = maxOrder (lastNonMonomialPart T s) := rfl
  rw [h]
  exact orderAt_le_maxOrder (lastNonMonomialPart T s) hB x

abbrev nonMonomialTriple (T : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) : MarkedIdealWithBoundary.{u} :=
  tripleAtLength T s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)

theorem isAdmissible_nonMonomialTriple (hG : PrincipalizationGeometryHypotheses.{u}) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) (hcont : NonMonomialOrderReductionContinues T s) :
    (nonMonomialTriple T s).IsAdmissibleImpl := by
  have hbase : (tripleAtLength T s (s.ideal s.length) T.mult).IsAdmissibleImpl := isAdmissible_tripleAtLength_2 hG hT s
  have hsplit : IsMonomialSplitting (s.boundary s.length) (s.ideal s.length)
      (monomialPart (s.boundary s.length) (s.ideal s.length)) (lastNonMonomialPart T s) :=
    isMonomialSplitting_lastNonMonomialPart hG hT s
  have hnz0 : NonzeroOnComponents (s.ideal s.length) := hbase.nonzeroOnComponents
  have hnz : NonzeroOnComponents (lastNonMonomialPart T s) :=
    hsplit.nonzeroOnComponents_nonMonomial hnz0
  have hmult : 1 ≤ maxOrderNonMonomial T s :=
    le_trans hT.one_le_mult ((nonMonomialOrderReductionContinues_iff T s).1 hcont).1
  exact ⟨hbase.charZero, hbase.locallyOfFiniteType, hnz, hmult, hbase.quasiCompactImpl, hbase.smooth,
    hbase.sncImpl⟩

end boundaryInProof_4

section Round

theorem isMarked_seqAtEnd_lastNonMonomialPart (hG : PrincipalizationGeometryHypotheses.{u}) {n : ℕ} {A B : PrincipalizationAssignment.{u}}
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (hcont : NonMonomialOrderReductionContinues T s) :
    (MarkedBlowupSequenceData.ofMarkedSequence
          (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
            (tripleAtLength_dim_le hG hT s _ _))).toBlowupSequenceData.IsMarked
      (s.proj s.length ≫ T.objSpec) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hμ : T.mult ≤ maxOrderNonMonomial T s := ((nonMonomialOrderReductionContinues_iff T s).1 hcont).1
  have hTop : (tripleAtLength T s (s.ideal s.length) T.mult).IsAdmissibleImpl := isAdmissible_tripleAtLength_2 hG hT s
  have haux : (nonMonomialTriple T s).IsAdmissibleImpl := isAdmissible_nonMonomialTriple hG hT s hcont
  have hsplit : IsMonomialSplitting (s.boundary s.length) (s.ideal s.length)
      (monomialPart (s.boundary s.length) (s.ideal s.length)) (lastNonMonomialPart T s) :=
    isMonomialSplitting_lastNonMonomialPart hG hT s
  have hdim' : (nonMonomialTriple T s).dim ≤ n :=
    le_trans (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)) hdim
  have hobImpl : (nonMonomialTriple T s).IsOrderBoundedByMult :=
    (MarkedIdealWithBoundary.isOrderBoundedByMult_iff (nonMonomialTriple T s)).2 fun x =>
      orderAt_lastNonMonomialPart_le_maxOrderNonMonomial hG hT s x
  have hordImpl := hspec.order_le (nonMonomialTriple T s) haux hdim' hobImpl
  exact isMarked_sequenceData_of_orderAt_le hG hTop hsplit hμ
    (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
      (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s))) hordImpl

def continuationByNonMonomialPart (hG : PrincipalizationGeometryHypotheses.{u}) {n : ℕ} {A B : PrincipalizationAssignment.{u}}
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (hcont : NonMonomialOrderReductionContinues T s) :
    MarkedBlowupSequenceData (s.proj s.length ≫ T.objSpec) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  BlowupSequenceData.toMarkedBlowupSequenceData
    (MarkedBlowupSequenceData.ofMarkedSequence
        (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
          (tripleAtLength_dim_le hG hT s _ _))).toBlowupSequenceData
    (s.proj s.length ≫ T.objSpec) (s.ideal s.length) T.mult (s.boundary s.length)
    (isMarked_seqAtEnd_lastNonMonomialPart hG hspec hT hdim s hcont)

@[simp]
theorem continuationByNonMonomialPart_length (hG : PrincipalizationGeometryHypotheses.{u}) {n : ℕ} {A B : PrincipalizationAssignment.{u}}
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (hcont : NonMonomialOrderReductionContinues T s) :
    (continuationByNonMonomialPart hG hspec hT hdim s hcont).length =
      (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
        (tripleAtLength_dim_le hG hT s _ _)).length := by
  exact MarkedBlowupSequenceData.ofMarkedSequence_length
    (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
      (tripleAtLength_dim_le hG hT s _ _))

private theorem orderAtLeastLocus_comap_iso_nonempty {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    (hp : AlgebraicGeometry.Smooth p) (e : Y ≅ X) (N : X.IdealSheafData) (c : ℕ)
    (hNeInProof : (orderAtLeastLocus N c).Nonempty) :
    (orderAtLeastLocus (N.comap e.hom) c).Nonempty := by
  have := hp
  have : AlgebraicGeometry.Smooth e.inv := inferInstance
  obtain ⟨x, hx⟩ := hNeInProof
  have hcomp : (N.comap e.hom).comap e.inv = N := by
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
    simp
  have hsub := image_orderAtLeastLocus_comap_subset k p e.inv (N.comap e.hom) c
  rw [hcomp] at hsub
  exact ⟨_, hsub (Set.mem_image_of_mem _ hx)⟩

theorem seqAtEnd_lastNonMonomialPart_length_pos (hG : PrincipalizationGeometryHypotheses.{u}) {n : ℕ} {A B : PrincipalizationAssignment.{u}}
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (hcont : NonMonomialOrderReductionContinues T s) :
    0 < (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
      (tripleAtLength_dim_le hG hT s _ _)).length := by
  have haux : (nonMonomialTriple T s).IsAdmissibleImpl := isAdmissible_nonMonomialTriple hG hT s hcont
  have hdim' : (nonMonomialTriple T s).dim ≤ n :=
    le_trans (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)) hdim
  have hobImpl : (nonMonomialTriple T s).IsOrderBoundedByMult :=
    (MarkedIdealWithBoundary.isOrderBoundedByMult_iff (nonMonomialTriple T s)).2 fun x =>
      orderAt_lastNonMonomialPart_le_maxOrderNonMonomial hG hT s x
  have key : 0 < (A (nonMonomialTriple T s)).length := by
    by_contra hzeroImpl
    have hlen : (A (nonMonomialTriple T s)).length = 0 := by omega
    have hres := hspec.resolvesImpl (nonMonomialTriple T s) haux hdim' hobImpl
    rw [MarkedSequenceOfBlowups.isResolution_iff] at hres
    rw [MarkedSequenceOfBlowups.lastIdeal_eq] at hres
    rw [hlen] at hres
    rw [MarkedSequenceOfBlowups.ideal_zero] at hres
    have := haux.charZero
    have hsm0 : AlgebraicGeometry.Smooth ((A (nonMonomialTriple T s)).projectionToSpec 0) :=
      MarkedSequenceOfBlowups.smooth_projectionToSpec effectiveCartierSupportContainsNoComponent haux
        (A (nonMonomialTriple T s)) 0 (Nat.zero_le _)
    have hNeInProof : (orderAtLeastLocus ((nonMonomialTriple T s).ideal.comap
        (A (nonMonomialTriple T s)).isoZero.hom) (nonMonomialTriple T s).mult).Nonempty :=
      orderAtLeastLocus_comap_iso_nonempty ((A (nonMonomialTriple T s)).projectionToSpec 0) hsm0
        (A (nonMonomialTriple T s)).isoZero (nonMonomialTriple T s).ideal
        (nonMonomialTriple T s).mult (((nonMonomialOrderReductionContinues_iff T s).1 hcont).2)
    exact absurd hres (Set.nonempty_iff_ne_empty.mp hNeInProof)
  exact key

theorem extendByNonMonomialPart_eq_append (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u}) {n : ℕ}
    {A B : PrincipalizationAssignment.{u}} (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl) (hdim : T.dim ≤ n)
    (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) (hcont : NonMonomialOrderReductionContinues T s) :
    extendByNonMonomialPart hinv T (principalizationOfDimLe T A) s =
      s.appendImpl (continuationByNonMonomialPart hG hspec hT hdim s hcont) hinv := by
  have h := appendLowerDimReduction_eq_append hinv T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
    (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s))
    (isMarked_seqAtEnd_lastNonMonomialPart hG hspec hT hdim s hcont)
  exact h

private theorem nonMonomialPartIdentity_4 {A B : Scheme.{u}} (hAB : A = B)
    (F : List B.IdealSheafData) (J : B.IdealSheafData) :
    nonMonomialPart (List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB)) F)
        (J.comap (eqToHom hAB)) = (nonMonomialPart F J).comap (eqToHom hAB) := by
  subst hAB
  simp only [eqToHom_refl]
  rw [list_map_comap_id]
  simp

theorem lastNonMonomialPartEqNonMonomial (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (t : MarkedBlowupSequenceData (s.proj s.length ≫ T.objSpec) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (ht : 0 < t.length)
    (h : (s.appendImpl t hinv).obj (s.appendImpl t hinv).length = t.obj t.length) :
    lastNonMonomialPart T (s.appendImpl t hinv) =
      (nonMonomialPart (t.boundary t.length) (t.ideal t.length)).comap (eqToHom h) := by
  have key : ∀ D : MarkedSchemeWithCenter.{u} T.base,
      D = (s.appendImpl t hinv).dataAt (s.appendImpl t hinv).length →
      ∀ hh : D.ambientImpl_2 = t.obj t.length,
        nonMonomialPart D.boundary D.ideal =
          (nonMonomialPart (t.boundary t.length) (t.ideal t.length)).comap (eqToHom hh) := by
    intro D hD
    subst hD
    rw [MarkedBlowupSequenceData.append_dataAt_last s t hinv ht]
    intro hh
    simp only [MarkedSchemeWithCenter.transport_ideal, MarkedSchemeWithCenter.transport_boundary]
    exact nonMonomialPartIdentity_4 hh (t.boundary t.length) (t.ideal t.length)
  exact key ((s.appendImpl t hinv).dataAt (s.appendImpl t hinv).length) rfl h

private def maxOrderNonMonomialPart {k : Type u} [Field k] (D : MarkedSchemeWithCenter.{u} k) : ℕ :=
  maxOrder (nonMonomialPart D.boundary D.ideal)

private theorem nonMonomialOrder_transport_eqToIso {k : Type u} [Field k] (D : MarkedSchemeWithCenter.{u} k)
    {Y : Scheme.{u}} (hY : Y = D.ambientImpl_2) :
    maxOrderNonMonomialPart (D.injectiveIdentity_2 (eqToIso hY)) = maxOrderNonMonomialPart D := by
  subst hY
  rw [eqToIso_refl, MarkedSchemeWithCenter.transport_refl]

private theorem isMonomialSplitting_of_boundary_eq_of_ideal_eq {X : Scheme.{u}}
    {E F : List X.IdealSheafData} {I J M N : X.IdealSheafData} (hE : E = F) (hI : I = J)
    (h : IsMonomialSplitting F J M N) : IsMonomialSplitting E I M N := by
  subst hE
  subst hI
  exact h

private theorem controlledTransform_ofMarkedSequence {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedSequenceOfBlowups p I m E) (J : X.IdealSheafData) (c : ℕ) (i : ℕ) :
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.controlledTransform J c i
      = MarkedSequenceOfBlowups.controlledTransform_3 s J c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      exact congrArg
        (fun Z : (s.schemeAt i).IdealSheafData =>
          residualByPow (Z.comap (s.transitionMapSucc i)) (s.exceptionalDivisor i) c) ih

private theorem continuationByNonMonomialPart_length_pos (hG : PrincipalizationGeometryHypotheses.{u}) {n : ℕ} {A B : PrincipalizationAssignment.{u}}
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (hcont : NonMonomialOrderReductionContinues T s) :
    0 < (continuationByNonMonomialPart hG hspec hT hdim s hcont).length := by
  rw [continuationByNonMonomialPart_length hG hspec hT hdim s hcont]
  exact seqAtEnd_lastNonMonomialPart_length_pos hG hspec hT hdim s hcont

private theorem continuationByNonMonomialPart_boundary_length (hG : PrincipalizationGeometryHypotheses.{u}) {n : ℕ}
    {A B : PrincipalizationAssignment.{u}}
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (hcont : NonMonomialOrderReductionContinues T s) :
    (continuationByNonMonomialPart hG hspec hT hdim s hcont).boundary
        (continuationByNonMonomialPart hG hspec hT hdim s hcont).length
      = (A (nonMonomialTriple T s)).boundary (A (nonMonomialTriple T s)).length :=
  boundaryFromEqBoundary (A (nonMonomialTriple T s)) (A (nonMonomialTriple T s)).length le_rfl

private theorem continuationByNonMonomialPart_ideal_length (hG : PrincipalizationGeometryHypotheses.{u}) {n : ℕ} {A B : PrincipalizationAssignment.{u}}
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (hcont : NonMonomialOrderReductionContinues T s) :
    (continuationByNonMonomialPart hG hspec hT hdim s hcont).ideal (continuationByNonMonomialPart hG hspec hT hdim s hcont).length
      = MarkedSequenceOfBlowups.controlledTransform_3 (A (nonMonomialTriple T s))
          (tripleAtLength T s (s.ideal s.length) T.mult).ideal
          (tripleAtLength T s (s.ideal s.length) T.mult).mult
          (A (nonMonomialTriple T s)).length :=
  controlledTransform_ofMarkedSequence
    (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
      (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)))
    (s.ideal s.length) T.mult
    (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
      (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s))).length

private theorem nonMonomialPart_continuationByNonMonomialPart_length (hG : PrincipalizationGeometryHypotheses.{u}) {n : ℕ}
    {A B : PrincipalizationAssignment.{u}}
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (hcont : NonMonomialOrderReductionContinues T s) :
    nonMonomialPart
        ((continuationByNonMonomialPart hG hspec hT hdim s hcont).boundary
          (continuationByNonMonomialPart hG hspec hT hdim s hcont).length)
        ((continuationByNonMonomialPart hG hspec hT hdim s hcont).ideal
          (continuationByNonMonomialPart hG hspec hT hdim s hcont).length)
      = (A (nonMonomialTriple T s)).ideal (A (nonMonomialTriple T s)).length := by
  have hmuImpl : T.mult ≤ maxOrderNonMonomial T s := ((nonMonomialOrderReductionContinues_iff T s).1 hcont).1
  have hTop : (tripleAtLength T s (s.ideal s.length) T.mult).IsAdmissibleImpl := isAdmissible_tripleAtLength_2 hG hT s
  have haux : (nonMonomialTriple T s).IsAdmissibleImpl := isAdmissible_nonMonomialTriple hG hT s hcont
  have hsplit : IsMonomialSplitting (s.boundary s.length) (s.ideal s.length)
      (monomialPart (s.boundary s.length) (s.ideal s.length)) (lastNonMonomialPart T s) :=
    isMonomialSplitting_lastNonMonomialPart hG hT s
  have hdim' : (nonMonomialTriple T s).dim ≤ n :=
    le_trans (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)) hdim
  have hobImpl : (nonMonomialTriple T s).IsOrderBoundedByMult :=
    (MarkedIdealWithBoundary.isOrderBoundedByMult_iff (nonMonomialTriple T s)).2 fun x =>
      orderAt_lastNonMonomialPart_le_maxOrderNonMonomial hG hT s x
  have hordA := hspec.order_le (nonMonomialTriple T s) haux hdim' hobImpl
  have hspImpl := (isMonomialSplitting_controlledTransform_monomialFactor hG hTop hsplit hmuImpl (A (nonMonomialTriple T s)) hordA
      (A (nonMonomialTriple T s)).length le_rfl).1
  have hvalid := isAdmissible_tripleAtLength_2 hG hTop (continuationByNonMonomialPart hG hspec hT hdim s hcont)
  exact hG.nonMonomialPartEqN _ hvalid _ _
    (isMonomialSplitting_of_boundary_eq_of_ideal_eq (continuationByNonMonomialPart_boundary_length hG hspec hT hdim s hcont)
      (continuationByNonMonomialPart_ideal_length hG hspec hT hdim s hcont) hspImpl)

private theorem maxOrder_idealAtLength_lt_maxOrderNonMonomial (hG : PrincipalizationGeometryHypotheses.{u}) {n : ℕ}
    {A B : PrincipalizationAssignment.{u}}
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (hcont : NonMonomialOrderReductionContinues T s) :
    maxOrder ((A (nonMonomialTriple T s)).ideal (A (nonMonomialTriple T s)).length)
      < maxOrderNonMonomial T s := by
  have hmuImpl : T.mult ≤ maxOrderNonMonomial T s := ((nonMonomialOrderReductionContinues_iff T s).1 hcont).1
  have hmu1 : 1 ≤ maxOrderNonMonomial T s := le_trans hT.one_le_mult hmuImpl
  have haux : (nonMonomialTriple T s).IsAdmissibleImpl := isAdmissible_nonMonomialTriple hG hT s hcont
  have hdim' : (nonMonomialTriple T s).dim ≤ n :=
    le_trans (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)) hdim
  have hobImpl : (nonMonomialTriple T s).IsOrderBoundedByMult :=
    (MarkedIdealWithBoundary.isOrderBoundedByMult_iff (nonMonomialTriple T s)).2 fun x =>
      orderAt_lastNonMonomialPart_le_maxOrderNonMonomial hG hT s x
  have hres := hspec.resolvesImpl (nonMonomialTriple T s) haux hdim' hobImpl
  rw [MarkedSequenceOfBlowups.isResolution_iff, MarkedSequenceOfBlowups.lastIdeal_eq] at hres
  exact maxOrder_ideal_length_lt_of_orderAtLeastLocus_eq_empty (A (nonMonomialTriple T s))
    (hspec.order_le (nonMonomialTriple T s) haux hdim' hobImpl) hres hmu1

theorem maxOrderNonMonomial_extendByNonMonomialPart_lt (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u}) {n : ℕ}
    {A B : PrincipalizationAssignment.{u}} (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl) (hdim : T.dim ≤ n)
    (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) (hcont : NonMonomialOrderReductionContinues T s) :
    maxOrderNonMonomial T (extendByNonMonomialPart hinv T (principalizationOfDimLe T A) s) < maxOrderNonMonomial T s := by
  have ht : 0 < (continuationByNonMonomialPart hG hspec hT hdim s hcont).length :=
    continuationByNonMonomialPart_length_pos hG hspec hT hdim s hcont
  have hconv : maxOrderNonMonomial T (s.appendImpl (continuationByNonMonomialPart hG hspec hT hdim s hcont) hinv)
      = maxOrder (nonMonomialPart
          ((continuationByNonMonomialPart hG hspec hT hdim s hcont).boundary
            (continuationByNonMonomialPart hG hspec hT hdim s hcont).length)
          ((continuationByNonMonomialPart hG hspec hT hdim s hcont).ideal
            (continuationByNonMonomialPart hG hspec hT hdim s hcont).length)) := by
    show maxOrderNonMonomialPart ((s.appendImpl (continuationByNonMonomialPart hG hspec hT hdim s hcont) hinv).dataAt
      (s.appendImpl (continuationByNonMonomialPart hG hspec hT hdim s hcont) hinv).length) = _
    rw [MarkedBlowupSequenceData.append_dataAt_last s (continuationByNonMonomialPart hG hspec hT hdim s hcont) hinv ht]
    exact nonMonomialOrder_transport_eqToIso _ _
  rw [extendByNonMonomialPart_eq_append hG hinv hspec hT hdim s hcont, hconv,
    nonMonomialPart_continuationByNonMonomialPart_length hG hspec hT hdim s hcont]
  exact maxOrder_idealAtLength_lt_maxOrderNonMonomial hG hspec hT hdim s hcont

end Round

section boundaryInProof_5

private theorem maxOrderNonMonomial_emptyMarkedBlowupSequenceData (T : MarkedIdealWithBoundary.{u}) :
    maxOrderNonMonomial T (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) =
      maxOrder (nonMonomialPart T.boundary T.ideal) := by
  rfl

private theorem maxOrderNonMonomial_iter_add_le_of_forall_le (hG : PrincipalizationGeometryHypotheses.{u})
    (hinv : ComapIsoInvariance.{u}) {n : ℕ}
    {A B : PrincipalizationAssignment.{u}} (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) (N : ℕ)
    (hallImpl : ∀ f : ℕ, f ≤ N → NonMonomialOrderReductionContinues T (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f)) (f : ℕ) :
    f ≤ N →
      maxOrderNonMonomial T (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f) + f ≤
        maxOrder (nonMonomialPart T.boundary T.ideal) := by
  induction f with
  | zero =>
      intro _
      have h0 : maxOrderNonMonomial T (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) 0) =
          maxOrder (nonMonomialPart T.boundary T.ideal) := by
        rw [nonMonomialOrderReductionIter_zero hinv T (principalizationOfDimLe T A)]
        exact maxOrderNonMonomial_emptyMarkedBlowupSequenceData T
      omega
  | succ f ih =>
      intro hf
      have hf' : f ≤ N := by omega
      have hc := hallImpl f hf'
      have hstepImpl := nonMonomialOrderReductionIter_succ_of_continues hinv T (principalizationOfDimLe T A) f hc
      have hlt := maxOrderNonMonomial_extendByNonMonomialPart_lt hG hinv hspec hT hdim
        (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f) hc
      have hihImpl := ih hf'
      rw [hstepImpl]
      omega

theorem nonMonomialOrderReductionContinues (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : (S : MarkedIdealWithBoundary.{u}) → S.dim ≤ T.dim → S.SequenceOfBlowups_2) {f g : ℕ} (hgf : g ≤ f)
    (h : NonMonomialOrderReductionContinues T (nonMonomialOrderReductionIter hinv T rc f)) :
    NonMonomialOrderReductionContinues T (nonMonomialOrderReductionIter hinv T rc g) := by
  by_contra hn
  have he := nonMonomialOrderReductionIter_eq_of_not_continues hinv T rc g hn f hgf
  rw [he] at h
  exact hn h

theorem maxOrderNonMonomialLeMaxOrder (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u}) {n : ℕ}
    {A B : PrincipalizationAssignment.{u}} (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) (f : ℕ)
    (hcont : NonMonomialOrderReductionContinues T (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f)) :
    maxOrderNonMonomial T (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f) + f ≤
      maxOrder (nonMonomialPart T.boundary T.ideal) :=
  maxOrderNonMonomial_iter_add_le_of_forall_le hG hinv hspec hT hdim f
    (fun _g hg => nonMonomialOrderReductionContinues hinv T (principalizationOfDimLe T A) hg hcont) f le_rfl

theorem not_nonMonomialOrderReductionContinues_nonMonomialOrderReduction (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u}) {n : ℕ}
    {A B : PrincipalizationAssignment.{u}} (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) :
    ¬ NonMonomialOrderReductionContinues T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) := by
  intro hcont
  rw [nonMonomialOrderReduction_eq hinv T (principalizationOfDimLe T A)] at hcont
  have hallImpl : ∀ f : ℕ, f ≤ maxOrder (nonMonomialPart T.boundary T.ideal) + 1 →
      NonMonomialOrderReductionContinues T (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f) := by
    intro f hf
    by_contra hnc
    have he := nonMonomialOrderReductionIter_eq_of_not_continues hinv T (principalizationOfDimLe T A) f hnc
      (maxOrder (nonMonomialPart T.boundary T.ideal) + 1) hf
    rw [he] at hcont
    exact hnc hcont
  have hfin := maxOrderNonMonomial_iter_add_le_of_forall_le hG hinv hspec hT hdim
    (maxOrder (nonMonomialPart T.boundary T.ideal) + 1) hallImpl
    (maxOrder (nonMonomialPart T.boundary T.ideal) + 1) le_rfl
  omega

theorem nonMonomialOrderReductionIter_eq_of_maxOrder_lt (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u}) {n : ℕ}
    {A B : PrincipalizationAssignment.{u}} (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) (g : ℕ)
    (hg : maxOrder (nonMonomialPart T.boundary T.ideal) + 1 ≤ g) :
    nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) g = nonMonomialOrderReduction hinv T (principalizationOfDimLe T A) := by
  have hnc : ¬ NonMonomialOrderReductionContinues T (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A)
      (maxOrder (nonMonomialPart T.boundary T.ideal) + 1)) := by
    rw [← nonMonomialOrderReduction_eq hinv T (principalizationOfDimLe T A)]
    exact not_nonMonomialOrderReductionContinues_nonMonomialOrderReduction hG hinv hspec hT hdim
  rw [nonMonomialOrderReduction_eq hinv T (principalizationOfDimLe T A)]
  exact nonMonomialOrderReductionIter_eq_of_not_continues hinv T (principalizationOfDimLe T A)
    (maxOrder (nonMonomialPart T.boundary T.ideal) + 1) hnc g hg

private theorem hasPrincipalizationCenter_of_principalizationCertificate {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (t : MarkedBlowupSequenceData p I m E) (μ i : ℕ)
    (hNeInProof : (↑(t.center i).support : Set ↥(t.obj i)).Nonempty)
    (hcert : PrincipalizationCertificate (t.obj i) (t.proj i ≫ p) (t.ideal i) μ
      (t.toMarkedSequenceOfBlowups.boundaryLocus i) (t.center i)) :
    HasPrincipalizationCenter μ (t.dataAt i) := by
  refine ⟨hNeInProof, ?_⟩
  rw [MarkedBlowupSequenceData.boundarySupport_dataAt]
  exact hcert

private theorem hasCenter_continuationByNonMonomialPart (hG : PrincipalizationGeometryHypotheses.{u}) {n : ℕ} {A B : PrincipalizationAssignment.{u}}
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (hcont : NonMonomialOrderReductionContinues T s) (i : ℕ)
    (hi : i < (continuationByNonMonomialPart hG hspec hT hdim s hcont).length) :
    HasPrincipalizationCenter T.mult ((continuationByNonMonomialPart hG hspec hT hdim s hcont).dataAt i) := by
  have haux : (nonMonomialTriple T s).IsAdmissibleImpl := isAdmissible_nonMonomialTriple hG hT s hcont
  have hdim' : (nonMonomialTriple T s).dim ≤ n :=
    le_trans (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)) hdim
  have hobImpl : (nonMonomialTriple T s).IsOrderBoundedByMult :=
    (MarkedIdealWithBoundary.isOrderBoundedByMult_iff (nonMonomialTriple T s)).2 fun x =>
      orderAt_lastNonMonomialPart_le_maxOrderNonMonomial hG hT s x
  have hmuImpl : T.mult ≤ maxOrderNonMonomial T s := ((nonMonomialOrderReductionContinues_iff T s).1 hcont).1
  have hTop : (tripleAtLength T s (s.ideal s.length) T.mult).IsAdmissibleImpl := isAdmissible_tripleAtLength_2 hG hT s
  have hsplit := isMonomialSplitting_lastNonMonomialPart hG hT s
  have hordImpl := hspec.order_le (nonMonomialTriple T s) haux hdim' hobImpl
  have hcertA := hspec.cert (nonMonomialTriple T s) haux hdim' hobImpl
  have hNeInProof := hspec.center_nonempty (nonMonomialTriple T s) haux hdim' hobImpl
  rw [continuationByNonMonomialPart_length hG hspec hT hdim s hcont] at hi
  have hprinc := principalizationCertificate_controlledTransform hG hTop hsplit hmuImpl
    (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
      (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s))) hordImpl hcertA i hi
  have hidl : (continuationByNonMonomialPart hG hspec hT hdim s hcont).ideal i =
      MarkedSequenceOfBlowups.controlledTransform_3
        (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
          (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)))
        (s.ideal s.length) T.mult i :=
    controlledTransform_ofMarkedSequence
      (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
        (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)))
      (s.ideal s.length) T.mult i
  have hproj : (continuationByNonMonomialPart hG hspec hT hdim s hcont).proj i =
      (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
        (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s))).objSpec i :=
    BlowupSequenceData.ofSequenceOfBlowups_projectionToBase
      (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
        (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s))).toSequenceOfBlowups i
  have hbdImpl : (continuationByNonMonomialPart hG hspec hT hdim s hcont).toMarkedSequenceOfBlowups.boundary i =
      (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
        (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s))).boundary i := by
    rw [MarkedBlowupSequenceData.toMarkedSequence_boundary]
    exact boundaryFromEqBoundary
      (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
        (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s))) i (le_of_lt hi)
  have hloc : (continuationByNonMonomialPart hG hspec hT hdim s hcont).toMarkedSequenceOfBlowups.boundaryLocus i =
      (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
        (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s))).boundaryLocus i := by
    apply Set.ext
    intro x
    rw [MarkedSequenceOfBlowups.mem_boundaryLocus_iff
      (continuationByNonMonomialPart hG hspec hT hdim s hcont).toMarkedSequenceOfBlowups i x]
    constructor
    · intro hx
      rw [hbdImpl] at hx
      exact (MarkedSequenceOfBlowups.mem_boundaryLocus_iff
        (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
          (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s))) i x).2 hx
    · intro hx
      have hx' := (MarkedSequenceOfBlowups.mem_boundaryLocus_iff
        (principalizationSeqAtEnd T (principalizationOfDimLe T A) s (lastNonMonomialPart T s) (maxOrderNonMonomial T s)
          (tripleAtLength_dim_le hG hT s (lastNonMonomialPart T s) (maxOrderNonMonomial T s))) i x).1 hx
      rw [← hbdImpl] at hx'
      exact hx'
  refine hasPrincipalizationCenter_of_principalizationCertificate (continuationByNonMonomialPart hG hspec hT hdim s hcont) T.mult i (hNeInProof i hi) ?_
  rw [hproj, hidl, hloc]
  exact hprinc

private theorem hasCenter_nonMonomialOrderReductionIter (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u}) {n : ℕ}
    {A B : PrincipalizationAssignment.{u}} (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) (f : ℕ) :
    ∀ i < (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f).length,
      HasPrincipalizationCenter T.mult ((nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f).dataAt i) := by
  induction f with
  | zero =>
      intro i hi
      rw [nonMonomialOrderReductionIter_zero hinv T (principalizationOfDimLe T A)] at hi
      rw [emptyMarkedBlowupSequenceData_length] at hi
      exact absurd hi (Nat.not_lt_zero i)
  | succ f ih =>
      by_cases hc : NonMonomialOrderReductionContinues T (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f)
      · have he : nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) (f + 1) =
            (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f).appendImpl
              (continuationByNonMonomialPart hG hspec hT hdim (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f) hc) hinv := by
          rw [nonMonomialOrderReductionIter_succ_of_continues hinv T (principalizationOfDimLe T A) f hc,
            extendByNonMonomialPart_eq_append hG hinv hspec hT hdim (nonMonomialOrderReductionIter hinv T (principalizationOfDimLe T A) f) hc]
        rw [he]
        intro i hi
        exact MarkedBlowupSequenceData.append_dataAt_of_forall _ _ hinv
          (fun D => HasPrincipalizationCenter T.mult D)
          (isInvariantUnderIso_hasPrincipalizationCenter hG.orderCertificateIsoInvariantOfMax T.mult) ih
          (fun j hj => hasCenter_continuationByNonMonomialPart hG hspec hT hdim _ hc j hj) i hi
      · rw [nonMonomialOrderReductionIter_succ_of_not_continues hinv T (principalizationOfDimLe T A) f hc]
        exact ih

theorem hasCenter_nonMonomialOrderReduction (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u}) {n : ℕ}
    {A B : PrincipalizationAssignment.{u}} (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)).length) :
    HasPrincipalizationCenter T.mult ((nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)).dataAt i) := by
  rw [nonMonomialOrderReduction_eq hinv T (principalizationOfDimLe T A)] at hi ⊢
  exact hasCenter_nonMonomialOrderReductionIter hG hinv hspec hT hdim _ i hi

theorem orderAt_lastNonMonomialPart_nonMonomialOrderReduction_lt (hG : PrincipalizationGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u}) {n : ℕ}
    {A B : PrincipalizationAssignment.{u}} (hspec : IsOrderReduction (fun d => d ≤ n) A B)
    {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl) (hdim : T.dim ≤ n)
    (x : ↥((nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)).obj (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)).length)) :
    orderAt (lastNonMonomialPart T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A))) x < ((T.mult : ℕ) : ℕ∞) := by
  have hB : ∀ y : ↥((nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)).obj (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)).length),
      orderAt (lastNonMonomialPart T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A))) y ≤
        ((maxOrderNonMonomial T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) : ℕ) : ℕ∞) :=
    fun y => orderAt_lastNonMonomialPart_le_maxOrderNonMonomial hG hT (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) y
  have : Nonempty
      ↥((nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)).obj (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)).length) := ⟨x⟩
  have hNeInProof : (orderAtLeastLocus (lastNonMonomialPart T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)))
      (maxOrder (lastNonMonomialPart T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A))))).Nonempty :=
    orderAtLeastLocus_maxOrder_nonempty (lastNonMonomialPart T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A))) hB
  have hnc : ¬ NonMonomialOrderReductionContinues T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) :=
    not_nonMonomialOrderReductionContinues_nonMonomialOrderReduction hG hinv hspec hT hdim
  rw [nonMonomialOrderReductionContinues_iff] at hnc
  have hmax : maxOrderNonMonomial T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A)) =
      maxOrder (lastNonMonomialPart T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A))) := rfl
  have hlt : maxOrder (lastNonMonomialPart T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A))) < T.mult := by
    by_contra hle
    push Not at hle
    exact hnc ⟨by rw [hmax]; exact hle, by rw [hmax]; exact hNeInProof⟩
  exact orderAt_lt_of_maxOrder_lt (lastNonMonomialPart T (nonMonomialOrderReduction hinv T (principalizationOfDimLe T A))) hB hlt x

end boundaryInProof_5

end FunctorialResolution

end
