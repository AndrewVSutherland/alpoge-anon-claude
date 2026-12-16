import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionAlgorithm
import R.ResolutionOfSingularities.MonomialPrincipalization.SequencePrefix
import R.ResolutionOfSingularities.MonomialPrincipalization.DisjointCentersPullback
import R.ResolutionOfSingularities.MonomialPrincipalization.SequenceOfBlowupsPullback
import R.ResolutionOfSingularities.MonomialPrincipalization.ComapSubmodule
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalizationBaseChange
import R.ResolutionOfSingularities.OrderReduction.MarkedBlowupSequenceBoundary
import R.ResolutionOfSingularities.OrderReduction.TunedMarkedBlowupSeq
import R.ResolutionOfSingularities.OrderReduction.BlowupSeqComparison
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.OrderReduction.MaxContactCoverProperties
import R.ResolutionOfSingularities.OrderReduction.BoundarySeparationBaseChange
import R.ResolutionOfSingularities.OrderReduction.SameNontrivialBoundary
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace TrivialDivisorContinuation

private theorem apply_congr {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (x : ↥A) : f x = g x := by
  subst h; rfl

private theorem mem_support_of_eq {A : Scheme.{u}} {M : A.IdealSheafData} {x y : ↥A} (h : x = y)
    (hx : y ∈ M.support) : x ∈ M.support := by
  subst h; exact hx

private theorem projectionToBase_zero_isoObjZero_inv_apply {W : Scheme.{u}} (n : FunctorialResolution.BlowupSequenceData W) (w : ↥W) :
    (n.proj 0) (n.isoZero.inv w) = w := by
  have h1 := apply_congr (FunctorialResolution.BlowupSequenceData.projectionToBase_zero_2 n) (n.isoZero.inv w)
  exact h1.trans (Scheme.inv_hom_apply n.isoZero w)

private theorem notMem_support_of_eq_top {A : Scheme.{u}} {M : A.IdealSheafData} (h : M = ⊤)
    (x : ↥A) : x ∉ M.support := by
  have h2 : (↑M.support : Set ↥A) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_eq_empty M).mp h
  intro hx
  have hx' : x ∈ (↑M.support : Set ↥A) := hx
  rw [h2] at hx'
  exact hx'

private theorem false_of_mem_support_comp {X' Y W Z : Scheme.{u}} (q : X' ⟶ Y) (pr : W ⟶ Y)
    (M : W.IdealSheafData)
    (hImageDisjoint : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ pr) z)
    (hz : g z ∈ M.support) : False :=
  hImageDisjoint (g z) hz x hx

private theorem false_of_mem_support_comp_comp {X' Y W Z Z' : Scheme.{u}} (q : X' ⟶ Y)
    (pr : W ⟶ Y) (M : W.IdealSheafData)
    (hImageDisjoint : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ Z') (h : Z' ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ (h ≫ pr)) z)
    (hz : h (g z) ∈ M.support) : False :=
  hImageDisjoint (h (g z)) hz x hx

theorem nonempty_pullback_appendLowerDimReduction_of_comap_eq_top
    (P : ℕ → Prop) (AImpl : ℕ → PrincipalizationAssignment.{u}) (BImpl : PrincipalizationAssignment.{u}) (j₁ : ℕ)
    (S : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (s' : MarkedBlowupSequenceData (NontrivialBoundary.pullbackWithNontrivialBoundary S q).objSpec
      (NontrivialBoundary.pullbackWithNontrivialBoundary S q).ideal (NontrivialBoundary.pullbackWithNontrivialBoundary S q).mult
      (NontrivialBoundary.pullbackWithNontrivialBoundary S q).boundary)
    (D : SequenceOfBlowupsPullback q s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (hstar : MaxContactCoverProperties.{u}) (hspec : IsBoundaryDivisorReduction P j₁ (AImpl j₁) BImpl)
    (hV : S.IsAdmissibleImpl) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (MaxContactCoverData.derivedTriple S s hft [] 0).dim)
    (hVc : (MaxContactCoverData.derivedTriple S s hft [] 0).IsAdmissibleImpl)
    (hj : j₁ < (s.boundary s.length).length)
    (hmiss_2 : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.lastMap = ⊤)
    (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (hdim : (MaxContactCoverData.derivedTriple S s hft [] 0).dim ≤ T.dim) :
    Nonempty (SequenceOfBlowupsPullback q s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T (fun S' _ i => AImpl i S') S s [] 0
        j₁).toMarkedSequenceOfBlowups.toSequenceOfBlowups) := by
  classical
  set Dj := (s.boundary s.length).get ⟨j₁, hj⟩ with hDtopDef
  have hmapeq : s.toMarkedSequenceOfBlowups.objSpec s.toMarkedSequenceOfBlowups.length = s.toBlowupSequenceData.proj s.length :=
    FunctorialResolution.BlowupSequenceData.toSequenceOfBlowups_projectionToBase s.toBlowupSequenceData s.length
  have hImageDisjoint : ∀ y : ↥(s.obj s.length), y ∈ Dj.support →
      ∀ x'' : ↥X', q x'' ≠ (s.toBlowupSequenceData.proj s.length) y := by
    intro y hy x'' hxy
    have hpb := D.isPullback_lastMap
    have hcomm : (s.toMarkedSequenceOfBlowups.objSpec s.toMarkedSequenceOfBlowups.length) y = q x'' :=
      (apply_congr hmapeq y).trans hxy.symm
    obtain ⟨w, hw1, -⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y x'' hcomm
    have h3 := apply_congr hpb.isoPullback_inv_fst w
    have h1 : D.lastMap (hpb.isoPullback.inv w) = y := h3.trans hw1
    have h4 : (hpb.isoPullback.inv w) ∈ (Dj.comap D.lastMap).support :=
      Scheme.IdealSheafData.mem_support_comap.mpr (mem_support_of_eq h1 hy)
    exact notMem_support_of_eq_top hmiss_2 _ h4
  have hb : (FunctorialResolution.MaxContactCoverData.derivedTriple S s hft [] 0).boundary = s.boundary s.length := by
    rw [FunctorialResolution.MaxContactCoverData.derivedTriple_boundary]
    simp
  have hj' : j₁ < (FunctorialResolution.MaxContactCoverData.derivedTriple S s hft [] 0).boundary.length := by
    rw [hb]; exact hj
  have hgetImpl : (FunctorialResolution.MaxContactCoverData.derivedTriple S s hft [] 0).boundary.get ⟨j₁, hj'⟩ = Dj := by
    rw [hDtopDef]
    have hgen : ∀ (L L' : List (s.obj s.length).IdealSheafData), L = L' →
        ∀ (h1 : j₁ < L.length) (h2 : j₁ < L'.length), L.get ⟨j₁, h1⟩ = L'.get ⟨j₁, h2⟩ := by
      rintro L L' rfl h1 h2
      rfl
    exact hgen _ _ hb hj' hj
  have hOB := FunctorialResolution.LowerDimReductionPullback.isOrderBoundedByMult_derivedTriple hstar S hV hm hO s hft [] 0 hVc
  have hbal := FunctorialResolution.LowerDimReductionPullback.isBalanced_derivedTriple hstar S hV hm hO s hft [] 0 hVc
  obtain ⟨Dv, bbImpl, -, hD0, hcen, hbtrue, hstrictD, -, -⟩ :=
    hspec.shape (FunctorialResolution.MaxContactCoverData.derivedTriple S s hft [] 0) hVc hP hOB hbal hj'
  have hInduction : ∀ r : ℕ,
      r ≤ (AImpl j₁ (FunctorialResolution.MaxContactCoverData.derivedTriple S s hft [] 0)).length →
      ∀ z : ↥((AImpl j₁ (FunctorialResolution.MaxContactCoverData.derivedTriple S s hft [] 0)).schemeAt r),
        z ∈ (Dv r).support →
        ((AImpl j₁ (FunctorialResolution.MaxContactCoverData.derivedTriple S s hft [] 0)).objSpec r) z
          ∈ Dj.support := by
    intro r
    induction r with
    | zero =>
      intro _ z hz
      rw [hD0, hgetImpl] at hz
      exact mem_support_of_eq (apply_congr (FunctorialResolution.SequenceOfBlowups.projectionToBase_zero _) z)
        (Scheme.IdealSheafData.mem_support_comap.mp hz)
    | succ r ih =>
      intro hr z hz
      have hrltImpl : r < (AImpl j₁ (FunctorialResolution.MaxContactCoverData.derivedTriple S s hft [] 0)).length := hr
      have hmem : ((AImpl j₁ (FunctorialResolution.MaxContactCoverData.derivedTriple S s hft [] 0)).transitionMapSucc r) z
          ∈ (Dv r).support := by
        by_cases hc : bbImpl = true ∧ r = 0
        · obtain ⟨hb1, hb2⟩ := hc
          subst hb2
          obtain ⟨-, -, hD1⟩ := hbtrue hb1
          have hz' : z ∈ (Dv 1).support := hz
          rw [hD1] at hz'
          exact Scheme.IdealSheafData.mem_support_comap.mp hz'
        · rw [hstrictD r hrltImpl hc] at hz
          exact FunctorialResolution.support_strictTransform_subset_preimage _ _ _ hz
      have hnext := ih (le_of_lt hrltImpl) _ hmem
      exact mem_support_of_eq (apply_congr (FunctorialResolution.SequenceOfBlowups.projectionToBase_succ _ r) z) hnext
  have hcent : ∀ nn : FunctorialResolution.BlowupSequenceData (s.obj s.length),
      nn = FunctorialResolution.BlowupSequenceData.ofSequenceOfBlowups
        (AImpl j₁ (FunctorialResolution.MaxContactCoverData.derivedTriple S s hft [] 0)).toSequenceOfBlowups →
      ∀ (r : ℕ) (z : ↥(nn.obj r)), z ∈ (nn.center r).support → r < nn.length →
        (nn.proj r) z ∈ Dj.support := by
    rintro nn rfl r z hz hr
    have hr' : r < (AImpl j₁ (FunctorialResolution.MaxContactCoverData.derivedTriple S s hft [] 0)).length := hr
    have hz2 : z ∈ ((AImpl j₁ (FunctorialResolution.MaxContactCoverData.derivedTriple S s hft [] 0)).center r).support :=
      hz
    have hmem := hInduction r (le_of_lt hr') z (hcen r hr' hz2)
    exact mem_support_of_eq (apply_congr (FunctorialResolution.BlowupSequenceData.ofSequenceOfBlowups_projectionToBase
      (AImpl j₁ (FunctorialResolution.MaxContactCoverData.derivedTriple S s hft [] 0)).toSequenceOfBlowups r) z) hmem
  have c : FunctorialResolution.SequenceOfBlowupsPullback q s'.toSequenceOfBlowupsAux s.toSequenceOfBlowupsAux := by
    rw [← FunctorialResolution.MarkedBlowupSequenceData.toMarkedSequence_toSequenceOfBlowups s,
        ← FunctorialResolution.MarkedBlowupSequenceData.toMarkedSequence_toSequenceOfBlowups s']
    exact D
  have hcd : ∀ (tt : FunctorialResolution.MarkedBlowupSequenceData (s.proj s.length ≫ S.objSpec)
      (s.ideal s.length) S.mult (s.boundary s.length)),
      (s.appendImpl tt hinv).toSequenceOfBlowupsAux = (s.toBlowupSequenceData.appendImpl tt.toBlowupSequenceData).toSequenceOfBlowupsAux := fun tt =>
    congrArg FunctorialResolution.BlowupSequenceData.toSequenceOfBlowupsAux
      ((FunctorialResolution.MarkedBlowupSequenceData.append_toBlowupSequenceData s tt hinv).trans rfl)
  have main : ∀ (tt : FunctorialResolution.MarkedBlowupSequenceData (s.proj s.length ≫ S.objSpec)
        (s.ideal s.length) S.mult (s.boundary s.length)),
      tt.toBlowupSequenceData = FunctorialResolution.BlowupSequenceData.ofSequenceOfBlowups
        (AImpl j₁ (FunctorialResolution.MaxContactCoverData.derivedTriple S s hft [] 0)).toSequenceOfBlowups →
      Nonempty (FunctorialResolution.SequenceOfBlowupsPullback q s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups
        (s.appendImpl tt hinv).toMarkedSequenceOfBlowups.toSequenceOfBlowups) := by
    intro tt httImpl
    have hcnImpl := hcent tt.toBlowupSequenceData httImpl
    rw [FunctorialResolution.MarkedBlowupSequenceData.toMarkedSequence_toSequenceOfBlowups s',
        FunctorialResolution.MarkedBlowupSequenceData.toMarkedSequence_toSequenceOfBlowups (s.appendImpl tt hinv), hcd tt]
    refine FunctorialResolution.SequenceOfBlowupsPullback.nonempty_append_of_disjoint_centers q s'.toBlowupSequenceData s.toBlowupSequenceData
      tt.toBlowupSequenceData c ?_
    intro i hi1 hi2Impl z hz x'' hx
    rcases eq_or_lt_of_le hi1 with he | hlt
    · subst he
      rw [FunctorialResolution.BlowupSequenceData.append_center_length] at hz
      rw [FunctorialResolution.BlowupSequenceData.projectionToBase_append_of_le_length _ _ (le_refl _)] at hx
      have hz1Impl := Scheme.IdealSheafData.mem_support_comap.mp hz
      have hz2 := Scheme.IdealSheafData.mem_support_comap.mp hz1Impl
      have hy := hcnImpl 0 _ hz2 (by omega)
      exact false_of_mem_support_comp q (s.toBlowupSequenceData.proj s.length) Dj hImageDisjoint _ z x'' hx
        (mem_support_of_eq (projectionToBase_zero_isoObjZero_inv_apply _ _).symm hy)
    · rw [FunctorialResolution.BlowupSequenceData.append_center_of_length_lt _ _ hlt] at hz
      rw [FunctorialResolution.BlowupSequenceData.projectionToBase_append_of_length_lt _ _ hlt] at hx
      have hz1Impl := Scheme.IdealSheafData.mem_support_comap.mp hz
      have hy := hcnImpl (i - s.toBlowupSequenceData.length) _ hz1Impl (by omega)
      exact false_of_mem_support_comp_comp q (s.toBlowupSequenceData.proj s.length) Dj hImageDisjoint _
        (tt.toBlowupSequenceData.proj (i - s.toBlowupSequenceData.length)) z x'' hx hy
  obtain ⟨hmkImpl, heq, -⟩ := FunctorialResolution.LowerDimReductionPullback.appendLowerDimReduction_eq_append hstar hinv T P AImpl BImpl j₁ hspec
      (fun S' _ i => AImpl i S') (fun _ _ _ => rfl) S hV hm hO s [] 0 hft hdim hP hVc
      (by simpa using hj) (fun rangeNatDegree_2 hDx => FunctorialResolution.BoundarySeparationBaseChange.orderAtLeastLocus_inter_support_eq_empty_of_mem_take_zero S s rangeNatDegree_2 hDx)
  rw [heq]
  exact main _ (FunctorialResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toBlowupSequenceData _ _ _ _ _ _)

def TrivialDivisorContinuation_2
    (P : ℕ → Prop) (AImpl : ℕ → PrincipalizationAssignment.{u}) (BImpl : PrincipalizationAssignment.{u}) (j₁ : ℕ)
    (S : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (s' : MarkedBlowupSequenceData (NontrivialBoundary.pullbackWithNontrivialBoundary S q).objSpec
      (NontrivialBoundary.pullbackWithNontrivialBoundary S q).ideal (NontrivialBoundary.pullbackWithNontrivialBoundary S q).mult
      (NontrivialBoundary.pullbackWithNontrivialBoundary S q).boundary)
    (D : SequenceOfBlowupsPullback q s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (hstar : MaxContactCoverProperties.{u}) (hspec : IsBoundaryDivisorReduction P j₁ (AImpl j₁) BImpl)
    (hV : S.IsAdmissibleImpl) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (MaxContactCoverData.derivedTriple S s hft [] 0).dim)
    (hVc : (MaxContactCoverData.derivedTriple S s hft [] 0).IsAdmissibleImpl)
    (hj : j₁ < (s.boundary s.length).length)
    (hmiss_2 : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.lastMap = ⊤)
    (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (hdim : (MaxContactCoverData.derivedTriple S s hft [] 0).dim ≤ T.dim) :
    SequenceOfBlowupsPullback q s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T (fun S' _ i => AImpl i S') S s [] 0
        j₁).toMarkedSequenceOfBlowups.toSequenceOfBlowups :=
  (nonempty_pullback_appendLowerDimReduction_of_comap_eq_top P AImpl BImpl j₁ S q s s' D hft hstar hspec hV hm hO hP hVc hj hmiss_2
    hinv T hdim).some

end TrivialDivisorContinuation

end FunctorialResolution

end
