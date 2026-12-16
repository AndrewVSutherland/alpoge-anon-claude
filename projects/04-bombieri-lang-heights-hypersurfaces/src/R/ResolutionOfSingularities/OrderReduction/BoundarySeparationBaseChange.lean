import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.StrictTransforms.AwayCoordGenEquivMvPolynomial
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.ResolutionOfSingularities.EtaleCoordinates.DerivativeIdealSheafSmoothPullback
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.ResolutionOfSingularities.OrderReduction.IsMaxContactHypersurface
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactIdeal
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactCoordinate
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.ConcatComparisonMap
import R.ResolutionOfSingularities.OrderReduction.AppendIsomorphism
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionAlgorithm
import R.ResolutionOfSingularities.OrderReduction.TunedMarkedBlowupSeq
import R.ResolutionOfSingularities.OrderReduction.LowerDimReductionSmoothPullback
import R.ResolutionOfSingularities.OrderReduction.BlowupSeqComparison
import R.ResolutionOfSingularities.OrderReduction.MaxContactGeometryHypotheses
import R.ResolutionOfSingularities.OrderReduction.CoverMaxContactIdeal
import R.ResolutionOfSingularities.OrderReduction.IndependenceOfHypersurface
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.BoundarySeparation
import R.ResolutionOfSingularities.OrderReduction.CoverTriple
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.OrderReduction.EmptyOrderLocusAfterReduction
import R.ResolutionOfSingularities.OrderReduction.MaxContactCoverProperties
import R.ResolutionOfSingularities.OrderReduction.StrictPullbackBlowupSeq
import R.ResolutionOfSingularities.OrderReduction.MaxContactHypersurfaceTransform
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedSequenceTransforms
import R.BlowupsOfSchemes.BlowupSequences.SequenceIsomorphism
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

theorem maxContactIdeal_comap (k : Type u) [Field k] {P Y : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) :
    maxContactIdeal k (g ≫ p) (A.comap g) μ = (maxContactIdeal k p A μ).comap g := by
  unfold maxContactIdeal
  exact derivIdealSheafIterate_comap k p g (μ - 1) A

private theorem restrictIdealIdentity_3 {P Y : Scheme.{u}} (g : Y ⟶ P) (J : P.IdealSheafData)
    (U : P.Opens) (V : Y.Opens) (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) :
    restrictIdeal (J.comap g) V =
      (restrictIdeal J U).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  have key : V.ι ≫ g = (Y.homOfLE hVU ≫ morphismRestrict g U) ≫ U.ι := by
    rw [Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  unfold FunctorialResolution.restrictIdeal
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, key]

private theorem etaleChartEqCoordIdeal {k : Type u} [Field k] {P Y : Scheme.{u}}
    {p : P ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    {U : P.Opens} {V : Y.Opens} (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) {n : ℕ}
    (c : EtaleChart p U n) (j : Fin n) :
    ((EtaleChart.comapEtale g c).restrictImpl hVU).coordIdeal {j} =
      (c.coordIdeal {j}).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  unfold FunctorialResolution.EtaleChart.coordIdeal
  simp [EtaleChart.restrict_mapImpl, EtaleChart.comapEtale_map]

theorem IsMaxContactHypersurface.isMaxContactHypersurfaceComap (k : Type u) [Field k] [CharZero k]
    {P Y : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A H : P.IdealSheafData) (μ : ℕ)
    (h : IsMaxContactHypersurface k p A μ H) :
    IsMaxContactHypersurface k (g ≫ p) (A.comap g) μ (H.comap g) := by
  rw [isMaxContactHypersurface_iff] at h ⊢
  intro y
  obtain ⟨U, hUaff, hyU, hcaseImpl⟩ := h (g.base y)
  have hTopologicalSpaceEqHyU : y ∈ (TopologicalSpace.Opens.map g.base).obj U := hyU
  obtain ⟨V, hVaff, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset hTopologicalSpaceEqHyU
  refine ⟨V, hVaff, hyV, ?_⟩
  rcases hcaseImpl with ⟨hdisj, htop⟩ | ⟨n, c, j, hcoord, hmcImpl⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [orderAtLeastLocusEqBase k p g A μ, Set.disjoint_left]
      intro a ha haVImpl
      have ha' : g.base a ∈ orderAtLeastLocus A μ := ha
      exact Set.disjoint_left.mp hdisj ha' (hVU haVImpl)
    · rw [restrictIdealIdentity_3 g H U V hVU, htop, Scheme.IdealSheafData.comap_top]
  · refine Or.inr ⟨n, (EtaleChart.comapEtale g c).restrictImpl hVU, j, ?_, ?_⟩
    · rw [restrictIdealIdentity_3 g H U V hVU, hcoord, etaleChartEqCoordIdeal g hVU c j]
    · refine (isMaxContactCoord_iff _ _ _ _ _ j).mpr ?_
      rw [maxContactIdeal_comap k p g A μ,
        restrictIdealIdentity_3 g (maxContactIdeal k p A μ) U V hVU,
        etaleChartEqCoordIdeal g hVU c j]
      exact Scheme.IdealSheafData.comap_mono _ ((isMaxContactCoord_iff _ _ _ _ c j).mp hmcImpl)

namespace BoundarySeparationBaseChange

def IsMaxContactInvariantBalancedTuned : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ → MaxOrderEq A μ →
      IsMaxContactInvariant k p (balancedTunedSheaf k p A μ) (tuningExponent μ)

def MaxContactHypersurfaceSmoothPullback : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (Y : Scheme.{u}) (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
      ∀ H : P.IdealSheafData, IsMaxContactHypersurface k p A μ H →
        IsMaxContactHypersurface k (g ≫ p) (A.comap g) μ (H.comap g)

theorem isLocallyNoetherian_schemeAt (rootMaxContactCoverProperties : MaxContactCoverProperties.{u}) (S : MarkedIdealWithBoundary.{u}) (hV : S.IsAdmissibleImpl)
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary) :
    ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i) := by
  intro i hi
  have hnoeth : AlgebraicGeometry.IsNoetherian (s.toMarkedSequenceOfBlowups.schemeAt i) :=
    MarkedSequenceOfBlowups.isNoetherian_schemeAt effectiveCartierSupportContainsNoComponent hV s.toMarkedSequenceOfBlowups i
      (s.le_toSequenceOfBlowups_length hi)
  show AlgebraicGeometry.IsLocallyNoetherian (s.toMarkedSequenceOfBlowups.schemeAt i)
  infer_instance

theorem isAdmissible_derivedTriple_nil (hstar : MaxContactCoverProperties.{u}) (S : MarkedIdealWithBoundary.{u}) (hV : S.IsAdmissibleImpl)
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.objSpec)) :
    (MaxContactCoverData.derivedTriple S s hft ([] : List (s.obj s.length).IdealSheafData) 0).IsAdmissibleImpl := by
  refine BoundarySeparationByMaxContact.isAdmissible_derivedTriple hstar S hV s hft [] 0 ?_
  have hlev : (S.existsLogCard s.toMarkedSequenceOfBlowups s.length).IsAdmissibleImpl :=
    MarkedIdealWithBoundary.IsAdmissibleImpl.existsLogCard effectiveCartierSupportContainsNoComponent hV s.toMarkedSequenceOfBlowups s.length
      (s.le_toSequenceOfBlowups_length (le_refl s.length))
  have h := hlev.sncImpl
  rw [MarkedIdealWithBoundary.transformAt_structureMorphism, MarkedIdealWithBoundary.transformAt_boundary,
    MarkedSequenceOfBlowups.projectionToSpec_eq, MarkedBlowupSequenceData.toMarkedSequence_projectionToBase] at h
  exact h

theorem orderAtLeastLocus_inter_support_eq_empty_of_mem_take_zero (S : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary) :
    ∀ D ∈ (s.boundary s.length).take 0,
      orderAtLeastLocus (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  simp at hD

private theorem exists_index_of_mem_take {α : Type*} :
    ∀ (L : List α) (n : ℕ) (D : α), D ∈ L.take n →
      ∃ i, ∃ hi : i < L.length, i < n ∧ L.get ⟨i, hi⟩ = D := by
  intro L
  induction L with
  | nil =>
    intro n D hD
    simp at hD
  | cons a t ih =>
    intro n D hD
    cases n with
    | zero => simp at hD
    | succ m =>
      have hD' : D ∈ a :: t.take m := hD
      rcases List.mem_cons.mp hD' with rfl | hD''
      · exact ⟨0, by simp, Nat.succ_pos m, rfl⟩
      · obtain ⟨i, hi, hinImpl, hgetImpl⟩ := ih m D hD''
        exact ⟨i + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hinImpl, hgetImpl⟩

theorem orderAtLeastLocus_inter_support_eq_empty_of_boundarySeparated (S : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary) (n : ℕ)
    (h : BoundarySeparationByMaxContact.BoundarySeparated S s n) :
    ∀ D ∈ (s.boundary s.length).take n,
      orderAtLeastLocus (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  obtain ⟨i, hi, hinImpl, hgetImpl⟩ := exists_index_of_mem_take (s.boundary s.length) n D hD
  have key := h i hinImpl hi
  rw [hgetImpl] at key
  exact key

theorem lt_length_nil_append_boundary_drop_zero (S : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h1 : s.boundaryFrom S.boundary s.length = s.boundary s.length :=
    MarkedBlowupSequenceData.toBlowupSequenceData_boundary_eq s s.length le_rfl
  have h2 : s.boundaryFrom S.boundary s.length
      = S.boundary.map (s.toBlowupSequenceData.injectiveIdentity_2 s.length) ++
        s.boundaryFrom ([] : List S.scheme.IdealSheafData) s.length :=
    BlowupSequenceData.boundary_eq_map_iteratedStrictTransform_append s.toBlowupSequenceData S.boundary s.length
  have h5 : S.boundary.length ≤ (s.boundary s.length).length := by
    rw [← h1, h2]
    simp only [List.length_append, List.length_map]
    omega
  simp only [List.nil_append, List.drop_zero]
  omega

theorem orderAt_pullbackTriple_le_mult (S : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    [AlgebraicGeometry.Smooth q] (hV : S.IsAdmissibleImpl)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) :
    ∀ x : ↥(LowerDimReductionPullback.pullbackTriple S q).scheme,
      orderAt (LowerDimReductionPullback.pullbackTriple S q).ideal x ≤ (((LowerDimReductionPullback.pullbackTriple S q).mult : ℕ) : ℕ∞) := by
  have : CharZero S.base := hV.charZero
  have : AlgebraicGeometry.Smooth S.objSpec := hV.smooth
  intro x
  have h : orderAt (S.ideal.comap q) x = orderAt S.ideal (q x) :=
    orderAt_comap S.base S.objSpec q S.ideal x
  exact le_trans (le_of_eq h) (hO (q x))

abbrev separateBoundaryOfFamily (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (A : ℕ → PrincipalizationAssignment.{u}) (S : MarkedIdealWithBoundary.{u}) (n : ℕ) :
    MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary :=
  MaxContactReduction.separateBoundary hinv T (fun S' _ i => A i S') S n

theorem separateBoundaryInvariant_separateBoundaryOfFamily (hstar : MaxContactCoverProperties.{u}) (hinv : ComapIsoInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → PrincipalizationAssignment.{u})
    (B : PrincipalizationAssignment.{u}) (hspec : ∀ j : ℕ, IsBoundaryDivisorReduction P j (A j) B)
    (T : MarkedIdealWithBoundary.{u}) (hPdimT : P T.dim) (S : MarkedIdealWithBoundary.{u}) (hV : S.IsAdmissibleImpl)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) (hdimS : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : InStrictNormalCrossingPosition S.objSpec [H])
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    BoundarySeparationByMaxContact.SeparateBoundaryInvariant S H (separateBoundaryOfFamily hinv T A S j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      show BoundarySeparationByMaxContact.SeparateBoundaryInvariant S H (separateBoundaryOfFamily hinv T A S 0) 0
      have h0 : separateBoundaryOfFamily hinv T A S 0
          = emptyMarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary :=
        MaxContactCoverData.separateBoundary_zero hinv T (fun S' _ i => A i S') S
      have h1 : (separateBoundaryOfFamily hinv T A S 0).toBlowupSequenceData = BlowupSequenceData.empty S.scheme :=
        Eq.trans
          (congrArg
            (fun s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary => s.toBlowupSequenceData) h0)
          (emptyMarkedBlowupSequenceData_toBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
      have hlen : (separateBoundaryOfFamily hinv T A S 0).length = 0 :=
        Eq.trans (congrArg (fun d : BlowupSequenceData S.scheme => d.length) h1)
          (BlowupSequenceData.empty_length S.scheme)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · intro i hi
        exact absurd hi (by omega)
      · exact BoundarySeparationByMaxContact.inStrictNormalCrossingPosition_iteratedStrictTransform_zero S (separateBoundaryOfFamily hinv T A S 0) H hH
  | succ n ih =>
      intro hj
      show BoundarySeparationByMaxContact.SeparateBoundaryInvariant S H (separateBoundaryOfFamily hinv T A S (n + 1)) (n + 1)
      have hjn : n < S.boundary.length := Nat.lt_of_succ_le hj
      have key : BoundarySeparationByMaxContact.SeparateBoundaryInvariant S H
          (MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T (fun S' _ i => A i S') S
            (separateBoundaryOfFamily hinv T A S n) [] 0 n) (n + 1) :=
        BoundarySeparationByMaxContact.separateBoundaryInvariant_appendLowerDimReduction hstar hinv P hmono A B hspec T hPdimT S hV hO
          hdimS H hH (separateBoundaryOfFamily hinv T A S n) n hjn (ih (Nat.le_of_succ_le hj))
      have hstepImpl : separateBoundaryOfFamily hinv T A S (n + 1)
          = MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T (fun S' _ i => A i S') S
              (separateBoundaryOfFamily hinv T A S n) [] 0 n :=
        MaxContactCoverData.separateBoundary_succ hinv T (fun S' _ i => A i S') S n
      rw [hstepImpl]
      exact key

private theorem isStrictPullback_of_length_eq_zero {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : SequenceOfBlowups X') (s : SequenceOfBlowups X) (ht : t.length = 0) (hs : s.length = 0) :
    IsStrictPullbackBlowupSeq g t s :=
  StrictPullbackBlowupSeq.isStrictPullback
    { comp := fun i hi =>
        eqToHom (congrArg t.schemeAt (by omega : i = 0)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.schemeAt (by omega : (0 : ℕ) = i))
      comp_zero := by simp
      pullback := fun i hi => absurd hi (by omega)
      length_eq := by rw [ht, hs]
      center_eq := fun i hi => absurd hi (by omega) }

private theorem length_separateBoundaryOfFamily_zero (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (A : ℕ → PrincipalizationAssignment.{u}) (S : MarkedIdealWithBoundary.{u}) :
    (separateBoundaryOfFamily hinv T A S 0).toMarkedSequenceOfBlowups.toSequenceOfBlowups.length = 0 := by
  have h0 : separateBoundaryOfFamily hinv T A S 0 = emptyMarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary :=
    MaxContactCoverData.separateBoundary_zero hinv T (fun S' _ i => A i S') S
  have h1 : (separateBoundaryOfFamily hinv T A S 0).toBlowupSequenceData = BlowupSequenceData.empty S.scheme :=
    Eq.trans
      (congrArg
        (fun s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary => s.toBlowupSequenceData) h0)
      (emptyMarkedBlowupSequenceData_toBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
  have hlen : (separateBoundaryOfFamily hinv T A S 0).length = 0 :=
    Eq.trans (congrArg (fun d : BlowupSequenceData S.scheme => d.length) h1)
      (BlowupSequenceData.empty_length S.scheme)
  exact hlen

private theorem dim_derivedTriple_le_dim (hstar : MaxContactCoverProperties.{u}) (S : MarkedIdealWithBoundary.{u})
    (hV : S.IsAdmissibleImpl) (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (MaxContactCoverData.derivedTriple S s hft extra keep).dim ≤ S.dim := by
  have h : krullDimSucc (s.toMarkedSequenceOfBlowups.schemeAt s.length) ≤ S.dim :=
    hstar.schemeDim_level_le S hV s.toMarkedSequenceOfBlowups s.length
      (s.le_toSequenceOfBlowups_length (le_refl s.length))
  show krullDimSucc (MaxContactCoverData.derivedTriple S s hft extra keep).scheme ≤ S.dim
  rw [MaxContactCoverData.derivedTriple_scheme]
  exact h

private theorem boundary_length_pullbackTriple (S : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}}
    (g : X' ⟶ S.scheme) : (LowerDimReductionPullback.pullbackTriple S g).boundary.length = S.boundary.length := by
  show (List.map (fun D : S.scheme.IdealSheafData => D.comap g) S.boundary).length
      = S.boundary.length
  simp

private theorem boundary_pullbackAlong_eq_map_comap (U : MarkedIdealWithBoundary.{u}) {Y : Scheme.{u}}
    (qq : Y ⟶ Spec (CommRingCat.of U.base)) (h : Y ⟶ U.scheme)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) :
    (U.pullbackAlong Y qq h).boundary = L.map (fun Dv => Dv.comap h) := by
  subst hL
  rfl

private theorem isAdmissible_withBoundary_of_eq (U : MarkedIdealWithBoundary.{u}) (hU : U.IsAdmissibleImpl)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) : (U.withBoundary L).IsAdmissibleImpl := by
  subst hL
  exact hU

private theorem length_toMarkedSequence_eq_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (b : SequenceOfBlowups X) (h : (BlowupSequenceData.ofSequenceOfBlowups b).IsMarked p I m E) (hb : b.length = 0) :
    ((BlowupSequenceData.ofSequenceOfBlowups b).toMarkedBlowupSequenceData p I m E h).length = 0 := hb

private theorem orderAt_le_mult_of_isOrderBoundedByMult (T : MarkedIdealWithBoundary.{u}) (h : T.IsOrderBoundedByMult) :
    ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞) := h

private theorem isMaxContactHypersurface_derivedTriple (S : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (E : (s.obj s.length).IdealSheafData)
    (inst : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactCoverData.derivedTriple S s hft extra keep).objSpec)
    (h : @IsMaxContactHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.objSpec) hft (LowerDimReductionPullback.tunedIdealAtLength S s hft) (tuningExponent S.mult) E) :
    @IsMaxContactHypersurface (MaxContactCoverData.derivedTriple S s hft extra keep).base
      (MaxContactCoverData.derivedTriple S s hft extra keep).instField
      (MaxContactCoverData.derivedTriple S s hft extra keep).scheme
      (MaxContactCoverData.derivedTriple S s hft extra keep).objSpec inst
      (MaxContactCoverData.derivedTriple S s hft extra keep).ideal
      (MaxContactCoverData.derivedTriple S s hft extra keep).mult E := h

private theorem isMaxContactHypersurface_strictTransformAtLength (hstar : MaxContactCoverProperties.{u})
    (S : MarkedIdealWithBoundary.{u})
    (hV : S.IsAdmissibleImpl) (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (HsImpl : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.objSpec],
      IsMaxContactHypersurface S.base S.objSpec S.ideal S.mult HsImpl)
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.objSpec)) :
    @IsMaxContactHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.objSpec) hft (LowerDimReductionPullback.tunedIdealAtLength S s hft) (tuningExponent S.mult)
      (MaxContactReduction.strictTransformAtLength s HsImpl) := by
  have := hV.charZero
  have := hV.smooth
  have := hV.locallyOfFiniteType
  have := BoundarySeparationByMaxContact.smooth_projectionToBase_comp hstar S hV s s.length (le_refl s.length)
  have := hft
  have h1 : IsMaxContactHypersurface S.base (s.proj s.length ≫ S.objSpec) (s.ideal s.length)
      S.mult (MaxContactReduction.iteratedStrictTransform s HsImpl s.length) :=
    isMaxContactHypersurface_iteratedStrictTransform hstar S hV hO HsImpl hH s s.length (le_refl s.length)
  rw [LowerDimReductionPullback.tunedIdealAtLength_eq_balancedTunedSheaf, MaxContactReduction.strictTransformAtLength_eq]
  exact BoundarySeparationByMaxContact.isMaxContactHypersurface_balancedTunedSheaf hstar S.base
    (s.proj s.length ≫ S.objSpec) (s.ideal s.length) S.mult hV.one_le_mult
    (fun x => LowerDimReductionPullback.orderAt_ideal_length_le hstar S hV hO s x)
    (MaxContactReduction.iteratedStrictTransform s HsImpl s.length) h1

private theorem isMaxContactHypersurface_comap_lastMap (hAdm : MaxContactHypersurfaceSmoothPullback.{u})
    (hstar : MaxContactCoverProperties.{u}) (S : MarkedIdealWithBoundary.{u}) (hV : S.IsAdmissibleImpl)
    {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (t : MarkedBlowupSequenceData (LowerDimReductionPullback.pullbackTriple S g).objSpec (LowerDimReductionPullback.pullbackTriple S g).ideal
      (LowerDimReductionPullback.pullbackTriple S g).mult (LowerDimReductionPullback.pullbackTriple S g).boundary)
    (D : StrictPullbackBlowupSeq g t.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
    (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (hftT : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (LowerDimReductionPullback.pullbackTriple S g).objSpec))
    (HsImpl : (s.obj s.length).IdealSheafData)
    (h : @IsMaxContactHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.objSpec) hftS (LowerDimReductionPullback.tunedIdealAtLength S s hftS) (tuningExponent S.mult) HsImpl)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (MaxContactCoverData.derivedTriple S s hftS extra keep).IsAdmissibleImpl) :
    @IsMaxContactHypersurface (LowerDimReductionPullback.pullbackTriple S g).base (LowerDimReductionPullback.pullbackTriple S g).instField
      (t.obj t.length) (t.proj t.length ≫ (LowerDimReductionPullback.pullbackTriple S g).objSpec) hftT
      (LowerDimReductionPullback.tunedIdealAtLength (LowerDimReductionPullback.pullbackTriple S g) t hftT)
      (tuningExponent (LowerDimReductionPullback.pullbackTriple S g).mult) (HsImpl.comap D.lastMap) := by
  have := hV.charZero
  have := BoundarySeparationByMaxContact.smooth_projectionToBase_comp hstar S hV s s.length (le_refl s.length)
  have := hftS
  have hsmImpl : AlgebraicGeometry.Smooth (LowerDimReductionPullback.pullbackMapAtLength S g s t D) :=
    LowerDimReductionPullback.smooth_pullbackMapAtLength S g s t D
  have hftg : AlgebraicGeometry.LocallyOfFiniteType
      (LowerDimReductionPullback.pullbackMapAtLength S g s t D ≫ (s.proj s.length ≫ S.objSpec)) := by
    rw [LowerDimReductionPullback.pullbackMapAtLength_comp_eq_pullbackTriple_structureMorphism S g s t D]
    exact hftT
  have key := hAdm S.base (s.obj s.length) (s.proj s.length ≫ S.objSpec) (t.obj t.length)
    (LowerDimReductionPullback.pullbackMapAtLength S g s t D) (LowerDimReductionPullback.tunedIdealAtLength S s hftS) (tuningExponent S.mult)
    (one_le_tuningExponent S.mult) HsImpl h
  exact @isMaxContactHypersurface_of_eq_of_eq_of_eq S.base S.instField (t.obj t.length)
    (LowerDimReductionPullback.pullbackMapAtLength S g s t D ≫ (s.proj s.length ≫ S.objSpec))
    (t.proj t.length ≫ (LowerDimReductionPullback.pullbackTriple S g).objSpec) hftg hftT
    ((LowerDimReductionPullback.tunedIdealAtLength S s hftS).comap (LowerDimReductionPullback.pullbackMapAtLength S g s t D))
    (LowerDimReductionPullback.tunedIdealAtLength (LowerDimReductionPullback.pullbackTriple S g) t hftT)
    (HsImpl.comap (LowerDimReductionPullback.pullbackMapAtLength S g s t D)) (HsImpl.comap (LowerDimReductionPullback.pullbackMapAtLength S g s t D))
    (tuningExponent S.mult)
    (LowerDimReductionPullback.pullbackMapAtLength_comp_eq_pullbackTriple_structureMorphism S g s t D)
    (LowerDimReductionPullback.tunedIdealAtLength_comap_pullbackMapAtLength S g s t D hftS hftT extra keep hVc) rfl key

private theorem isAdmissible_derivedTriple_pullbackTriple (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u})
    (S : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] (hV' : (LowerDimReductionPullback.pullbackTriple S g).IsAdmissibleImpl)
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (t : MarkedBlowupSequenceData (LowerDimReductionPullback.pullbackTriple S g).objSpec (LowerDimReductionPullback.pullbackTriple S g).ideal
      (LowerDimReductionPullback.pullbackTriple S g).mult (LowerDimReductionPullback.pullbackTriple S g).boundary)
    (D : StrictPullbackBlowupSeq g t.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
    (hNsImpl : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hNt : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (hftT : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (LowerDimReductionPullback.pullbackTriple S g).objSpec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (MaxContactCoverData.derivedTriple S s hftS extra keep).IsAdmissibleImpl) :
    (MaxContactCoverData.derivedTriple (LowerDimReductionPullback.pullbackTriple S g) t hftT
      (LowerDimReductionPullback.comapBoundaryPullback S g s t D extra) keep).IsAdmissibleImpl := by
  have hsmImpl : AlgebraicGeometry.Smooth (LowerDimReductionPullback.pullbackMapAtLength S g s t D) :=
    LowerDimReductionPullback.smooth_pullbackMapAtLength S g s t D
  have hlev : ((LowerDimReductionPullback.pullbackTriple S g).existsLogCard t.toMarkedSequenceOfBlowups t.length).IsAdmissibleImpl :=
    MarkedIdealWithBoundary.IsAdmissibleImpl.existsLogCard effectiveCartierSupportContainsNoComponent hV' t.toMarkedSequenceOfBlowups t.length
      (t.le_toSequenceOfBlowups_length (le_refl t.length))
  have hqc0 := hlev.quasiCompactImpl
  rw [MarkedIdealWithBoundary.transformAt_structureMorphism, MarkedSequenceOfBlowups.projectionToSpec_eq,
    MarkedBlowupSequenceData.toMarkedSequence_projectionToBase] at hqc0
  have hqcA : AlgebraicGeometry.QuasiCompact
      (LowerDimReductionPullback.pullbackMapAtLength S g s t D ≫ (s.proj s.length ≫ S.objSpec)) := by
    rw [LowerDimReductionPullback.pullbackMapAtLength_comp_eq_pullbackTriple_structureMorphism S g s t D]
    exact hqc0
  have hpb := @OrderReduction.OrderReductionHypotheses_2.valid_pullbackAlong hinImpl
    (MaxContactCoverData.derivedTriple S s hftS extra keep) hVc (t.obj t.length)
    (LowerDimReductionPullback.pullbackMapAtLength S g s t D ≫ (MaxContactCoverData.derivedTriple S s hftS extra keep).objSpec)
    (LowerDimReductionPullback.pullbackMapAtLength S g s t D) hsmImpl hqcA rfl
  have hbd1 : ((MaxContactCoverData.derivedTriple S s hftS extra keep).pullbackAlong (t.obj t.length)
      (LowerDimReductionPullback.pullbackMapAtLength S g s t D ≫ (MaxContactCoverData.derivedTriple S s hftS extra keep).objSpec)
      (LowerDimReductionPullback.pullbackMapAtLength S g s t D)).boundary
      = (extra ++ (s.boundary s.length).drop keep).map
          (fun Dv => Dv.comap (LowerDimReductionPullback.pullbackMapAtLength S g s t D)) :=
    boundary_pullbackAlong_eq_map_comap (MaxContactCoverData.derivedTriple S s hftS extra keep)
      (LowerDimReductionPullback.pullbackMapAtLength S g s t D ≫ (MaxContactCoverData.derivedTriple S s hftS extra keep).objSpec)
      (LowerDimReductionPullback.pullbackMapAtLength S g s t D) _
      (MaxContactCoverData.derivedTriple_boundary S s hftS extra keep)
  have hbd2 : (extra ++ (s.boundary s.length).drop keep).map
        (fun Dv => Dv.comap (LowerDimReductionPullback.pullbackMapAtLength S g s t D))
      = LowerDimReductionPullback.comapBoundaryPullback S g s t D extra ++ (t.boundary t.length).drop keep := by
    rw [List.map_append, List.map_drop, LowerDimReductionPullback.boundary_eq_map_comap_pullbackMapAtLength S g s t D hNsImpl hNt]
  rw [← LowerDimReductionPullback.pullbackAlong_derivedTriple_eq_2 S g s t D hftS hftT extra keep hVc]
  exact isAdmissible_withBoundary_of_eq _ hpb _ (hbd1.trans hbd2)

private theorem isomorphic_appendLowerDimReduction_of_isMaxContactHypersurface (hstar : MaxContactCoverProperties.{u})
    (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u}) (hMC : IsMaxContactInvariantBalancedTuned.{u})
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u})
    (hspec : ∀ j : ℕ, IsBoundaryDivisorReduction P j (A j) B)
    (T : MarkedIdealWithBoundary.{u}) (hPdimT : P T.dim) (S : MarkedIdealWithBoundary.{u}) (hV : S.IsAdmissibleImpl)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) (hdimS : S.dim ≤ T.dim)
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (keep : ℕ) (E1Impl E2 : (s.obj s.length).IdealSheafData)
    (hV1 : (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).IsAdmissibleImpl)
    (hV2 : (MaxContactCoverData.derivedTriple S s hft [E2] keep).IsAdmissibleImpl)
    (hR1 : @IsMaxContactHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.objSpec) hft (LowerDimReductionPullback.tunedIdealAtLength S s hft) (tuningExponent S.mult) E1Impl)
    (hR2Impl : @IsMaxContactHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.objSpec) hft (LowerDimReductionPullback.tunedIdealAtLength S s hft) (tuningExponent S.mult) E2)
    (hsep : ∀ Dv ∈ (s.boundary s.length).take keep,
      orderAtLeastLocus (s.ideal s.length) S.mult ∩ (Dv.support : Set ↥(s.obj s.length)) = ∅) :
    (MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T (fun S' _ i => A i S') S s [E1Impl] keep
        0).toMarkedSequenceOfBlowups.toSequenceOfBlowups.IsomorphicImpl_2
      (MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T (fun S' _ i => A i S') S s [E2] keep
        0).toMarkedSequenceOfBlowups.toSequenceOfBlowups := by
  classical
  have hdim1 : (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).dim ≤ T.dim :=
    le_trans (dim_derivedTriple_le_dim hstar S hV s hft [E1Impl] keep) hdimS
  have hdim2 : (MaxContactCoverData.derivedTriple S s hft [E2] keep).dim ≤ T.dim :=
    le_trans (dim_derivedTriple_le_dim hstar S hV s hft [E2] keep) hdimS
  have hj1 : 0 < ([E1Impl] ++ (s.boundary s.length).drop keep).length := by simp
  have hj2 : 0 < ([E2] ++ (s.boundary s.length).drop keep).length := by simp
  obtain ⟨hmk1, hc1, -⟩ := LowerDimReductionPullback.appendLowerDimReduction_eq_append hstar hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [E1Impl] keep hft hdim1
    (hmono _ _ hdim1 hPdimT) hV1 hj1 hsep
  obtain ⟨hmk2, hc2Impl, -⟩ := LowerDimReductionPullback.appendLowerDimReduction_eq_append hstar hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [E2] keep hft hdim2
    (hmono _ _ hdim2 hPdimT) hV2 hj2 hsep
  rw [hc1, hc2Impl]
  by_cases hNeInProof : (orderAtLeastLocus (s.ideal s.length) S.mult).Nonempty
  · have := hV.charZero
    have := BoundarySeparationByMaxContact.smooth_projectionToBase_comp hstar S hV s s.length (le_refl s.length)
    have := hft
    have hmax : MaxOrderEq (s.ideal s.length) S.mult :=
      LowerDimReductionPullback.maxOrderEq_ideal_length_of_nonempty hstar S hV hO s hNeInProof
    have hbdT : (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).boundary
        = E1Impl :: (s.boundary s.length).drop keep :=
      MaxContactCoverData.derivedTriple_boundary S s hft [E1Impl] keep
    have hA1 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).objSpec],
        IsMaxContactHypersurface (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).base
          (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).objSpec
          (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).ideal
          (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).mult E1Impl := by
      intro inst
      exact isMaxContactHypersurface_derivedTriple S s hft [E1Impl] keep E1Impl inst hR1
    have hA2 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).objSpec],
        IsMaxContactHypersurface (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).base
          (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).objSpec
          (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).ideal
          (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).mult E2 := by
      intro inst
      exact isMaxContactHypersurface_derivedTriple S s hft [E1Impl] keep E2 inst hR2Impl
    have hMCinv : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).objSpec],
        IsMaxContactInvariant (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).base
          (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).objSpec
          (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).ideal
          (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep).mult := by
      intro inst
      rw [MaxContactCoverData.derivedTriple_mult, LowerDimReductionPullback.ideal_derivedTriple, LowerDimReductionPullback.tunedIdealAtLength_eq_balancedTunedSheaf]
      exact hMC S.base (s.obj s.length) (s.proj s.length ≫ S.objSpec) (s.ideal s.length)
        S.mult hV.one_le_mult hmax
    have hEqImpl := DivisorReductionIndependence.isomorphic_withBoundary_cons_of_isMaxContactHypersurface hinImpl P hmono (A 0) B (hspec 0)
      (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep) hV1 (hmono _ _ hdim1 hPdimT)
      (orderAt_le_mult_of_isOrderBoundedByMult _
        (LowerDimReductionPullback.isOrderBoundedByMult_derivedTriple hstar S hV hV.one_le_mult hO s hft [E1Impl] keep hV1))
      (fun _ => LowerDimReductionPullback.isBalanced_derivedTriple hstar S hV hV.one_le_mult hO s hft [E1Impl] keep hV1)
      hMCinv ((s.boundary s.length).drop keep) E1Impl E2 hbdT hV2 hA1 hA2
    refine MarkedBlowupSequenceData.append_isomorphic_of_isomorphic s _ _ hinv ?_
    exact SequenceOfBlowups.IsomorphicImpl_2.trans
      (BlowupSequenceData.ofSequenceOfBlowups_toSequenceOfBlowups_isomorphic
        (A 0 (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep)).toSequenceOfBlowups)
      (SequenceOfBlowups.IsomorphicImpl_2.trans hEqImpl
        (SequenceOfBlowups.IsomorphicImpl_2.symm
          (BlowupSequenceData.ofSequenceOfBlowups_toSequenceOfBlowups_isomorphic
            (A 0 (MaxContactCoverData.derivedTriple S s hft [E2] keep)).toSequenceOfBlowups)))
  · have hempty : orderAtLeastLocus (s.ideal s.length) S.mult = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hNeInProof
    have hl1Impl : (A 0 (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep)).length = 0 :=
      LowerDimReductionPullback.length_eq_zero_of_orderAtLeastLocus_eq_empty_2 hstar P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [E1Impl] keep (hmono _ _ hdim1 hPdimT) hV1 hj1 hempty
    have hl2Impl : (A 0 (MaxContactCoverData.derivedTriple S s hft [E2] keep)).length = 0 :=
      LowerDimReductionPullback.length_eq_zero_of_orderAtLeastLocus_eq_empty_2 hstar P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [E2] keep (hmono _ _ hdim2 hPdimT) hV2 hj2 hempty
    have e1 := MarkedBlowupSequenceData.append_isomorphic_of_length_eq_zero s _ hinv
      (length_toMarkedSequence_eq_zero (s.proj s.length ≫ S.objSpec) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (MaxContactCoverData.derivedTriple S s hft [E1Impl] keep)).toSequenceOfBlowups
        hmk1 hl1Impl)
    have e2 := MarkedBlowupSequenceData.append_isomorphic_of_length_eq_zero s _ hinv
      (length_toMarkedSequence_eq_zero (s.proj s.length ≫ S.objSpec) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (MaxContactCoverData.derivedTriple S s hft [E2] keep)).toSequenceOfBlowups
        hmk2 hl2Impl)
    exact SequenceOfBlowups.IsomorphicImpl_2.trans e1 (SequenceOfBlowups.IsomorphicImpl_2.symm e2)

theorem isStrictPullbackBlowupSeq_reduceAlongHypersurface (hstar : MaxContactCoverProperties.{u}) (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u})
    (hMC : IsMaxContactInvariantBalancedTuned.{u}) (hAdm : MaxContactHypersurfaceSmoothPullback.{u})
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u})
    (hspec : ∀ j : ℕ, IsBoundaryDivisorReduction P j (A j) B)
    (T : MarkedIdealWithBoundary.{u}) (hPdimT : P T.dim)
    (S : MarkedIdealWithBoundary.{u}) (hV : S.IsAdmissibleImpl)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) (hdimS : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.objSpec],
      IsMaxContactHypersurface S.base S.objSpec S.ideal S.mult H)
    (hHsnc : InStrictNormalCrossingPosition S.objSpec [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.Flat q] [AlgebraicGeometry.Surjective q]
    (hV' : (LowerDimReductionPullback.pullbackTriple S q).IsAdmissibleImpl) (hdim' : (LowerDimReductionPullback.pullbackTriple S q).dim ≤ T.dim)
    (H' : (LowerDimReductionPullback.pullbackTriple S q).scheme.IdealSheafData)
    (hHImpl : ∀ [AlgebraicGeometry.LocallyOfFiniteType (LowerDimReductionPullback.pullbackTriple S q).objSpec],
      IsMaxContactHypersurface (LowerDimReductionPullback.pullbackTriple S q).base (LowerDimReductionPullback.pullbackTriple S q).objSpec
        (LowerDimReductionPullback.pullbackTriple S q).ideal (LowerDimReductionPullback.pullbackTriple S q).mult H')
    (inStrictNormalCrossingPositionBase : InStrictNormalCrossingPosition (LowerDimReductionPullback.pullbackTriple S q).objSpec [H']) :
    IsStrictPullbackBlowupSeq q
      (MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S') (LowerDimReductionPullback.pullbackTriple S q)
        H').toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactReduction.reduceAlongHypersurface hinv T (fun S' _ i => A i S') S H).toMarkedSequenceOfBlowups.toSequenceOfBlowups := by
  classical
  have hO' := orderAt_pullbackTriple_le_mult S q hV hO
  have hLen : (LowerDimReductionPullback.pullbackTriple S q).boundary.length = S.boundary.length :=
    boundary_length_pullbackTriple S q
  have key : ∀ n : ℕ, n ≤ S.boundary.length →
      IsStrictPullbackBlowupSeq q
        (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) n).toMarkedSequenceOfBlowups.toSequenceOfBlowups
        (separateBoundaryOfFamily hinv T A S n).toMarkedSequenceOfBlowups.toSequenceOfBlowups := by
    intro n
    induction n with
    | zero =>
        intro _
        exact isStrictPullback_of_length_eq_zero q _ _
          (length_separateBoundaryOfFamily_zero hinv T A (LowerDimReductionPullback.pullbackTriple S q))
          (length_separateBoundaryOfFamily_zero hinv T A S)
    | succ m ih =>
        intro hm
        have hm' : m < S.boundary.length := lt_of_lt_of_le (Nat.lt_succ_self m) hm
        have D := (ih (le_of_lt hm')).toStrictPullbackBlowupSeq
        have hftS := BoundarySeparationByMaxContact.locallyOfFiniteType_projectionToBase_comp hstar S hV
          (separateBoundaryOfFamily hinv T A S m) (separateBoundaryOfFamily hinv T A S m).length le_rfl
        have hftT := BoundarySeparationByMaxContact.locallyOfFiniteType_projectionToBase_comp hstar
          (LowerDimReductionPullback.pullbackTriple S q) hV' (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) m)
          (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) m).length le_rfl
        have hdim : (MaxContactCoverData.derivedTriple S (separateBoundaryOfFamily hinv T A S m) hftS
            ([] : List ((separateBoundaryOfFamily hinv T A S m).obj
              (separateBoundaryOfFamily hinv T A S m).length).IdealSheafData) 0).dim ≤ T.dim :=
          le_trans (dim_derivedTriple_le_dim hstar S hV (separateBoundaryOfFamily hinv T A S m) hftS [] 0) hdimS
        have hdimb : (MaxContactCoverData.derivedTriple (LowerDimReductionPullback.pullbackTriple S q)
            (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) m) hftT
            ([] : List ((separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) m).obj
              (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) m).length).IdealSheafData)
            0).dim ≤ T.dim :=
          le_trans (dim_derivedTriple_le_dim hstar (LowerDimReductionPullback.pullbackTriple S q) hV'
            (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) m) hftT [] 0) hdim'
        have hres := LowerDimReductionPullback.nonempty_strictPullback_appendLowerDimReduction S q (separateBoundaryOfFamily hinv T A S m)
          (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) m) D hstar hinv T P A B m (hspec m)
          (fun S' _ i => A i S') (fun _ _ _ => rfl) [] 0 hftS hftT hV hV.one_le_mult hO
          (isLocallyNoetherian_schemeAt hstar S hV (separateBoundaryOfFamily hinv T A S m)) hV' hO'
          (isLocallyNoetherian_schemeAt hstar (LowerDimReductionPullback.pullbackTriple S q) hV'
            (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) m))
          hdim (hmono _ _ hdim hPdimT)
          (isAdmissible_derivedTriple_nil hstar S hV (separateBoundaryOfFamily hinv T A S m) hftS)
          (lt_length_nil_append_boundary_drop_zero S (separateBoundaryOfFamily hinv T A S m) m hm')
          (orderAtLeastLocus_inter_support_eq_empty_of_mem_take_zero S (separateBoundaryOfFamily hinv T A S m))
          hdimb (hmono _ _ hdimb hPdimT)
          (isAdmissible_derivedTriple_nil hstar (LowerDimReductionPullback.pullbackTriple S q) hV'
            (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) m) hftT)
          (lt_length_nil_append_boundary_drop_zero (LowerDimReductionPullback.pullbackTriple S q)
            (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) m) m (by rw [hLen]; exact hm'))
          (orderAtLeastLocus_inter_support_eq_empty_of_mem_take_zero (LowerDimReductionPullback.pullbackTriple S q)
            (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) m))
        have e1 : separateBoundaryOfFamily hinv T A S (m + 1)
            = MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T (fun S' _ i => A i S') S
              (separateBoundaryOfFamily hinv T A S m) [] 0 m :=
          MaxContactCoverData.separateBoundary_succ hinv T (fun S' _ i => A i S') S m
        have e2 : separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) (m + 1)
            = MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T (fun S' _ i => A i S') (LowerDimReductionPullback.pullbackTriple S q)
              (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) m) [] 0 m :=
          MaxContactCoverData.separateBoundary_succ hinv T (fun S' _ i => A i S') (LowerDimReductionPullback.pullbackTriple S q) m
        rw [e1, e2]
        exact hres.elim fun D' => D'.isStrictPullback
  have hftS2 := BoundarySeparationByMaxContact.locallyOfFiniteType_projectionToBase_comp hstar S hV
    (separateBoundaryOfFamily hinv T A S S.boundary.length)
    (separateBoundaryOfFamily hinv T A S S.boundary.length).length le_rfl
  have hftT2 := BoundarySeparationByMaxContact.locallyOfFiniteType_projectionToBase_comp hstar (LowerDimReductionPullback.pullbackTriple S q) hV'
    (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length)
    (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length).length le_rfl
  have hTS := separateBoundaryInvariant_separateBoundaryOfFamily hstar hinv P hmono A B hspec T hPdimT S hV hO
    hdimS H hHsnc S.boundary.length le_rfl
  have hTS' := separateBoundaryInvariant_separateBoundaryOfFamily hstar hinv P hmono A B hspec T hPdimT
    (LowerDimReductionPullback.pullbackTriple S q) hV' hO' hdim' H' inStrictNormalCrossingPositionBase (LowerDimReductionPullback.pullbackTriple S q).boundary.length le_rfl
  rw [hLen] at hTS'
  have hsncF0 := inStrictNormalCrossingPosition_iteratedStrictTransform_cons_drop hstar S hV hO H
    (@hH hV.locallyOfFiniteType) (separateBoundaryOfFamily hinv T A S S.boundary.length) hTS.2.2
    (separateBoundaryOfFamily hinv T A S S.boundary.length).length le_rfl
  rw [← MaxContactReduction.strictTransformAtLength_eq] at hsncF0
  have hVcF := BoundarySeparationByMaxContact.isAdmissible_derivedTriple hstar S hV
    (separateBoundaryOfFamily hinv T A S S.boundary.length) hftS2
    [MaxContactReduction.strictTransformAtLength (separateBoundaryOfFamily hinv T A S S.boundary.length) H]
    S.boundary.length hsncF0
  have hsncF0' := inStrictNormalCrossingPosition_iteratedStrictTransform_cons_drop hstar (LowerDimReductionPullback.pullbackTriple S q) hV' hO' H'
    (@hHImpl hV'.locallyOfFiniteType)
    (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length) hTS'.2.2
    (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length).length le_rfl
  rw [← MaxContactReduction.strictTransformAtLength_eq, hLen] at hsncF0'
  have hVcF' := BoundarySeparationByMaxContact.isAdmissible_derivedTriple hstar (LowerDimReductionPullback.pullbackTriple S q) hV'
    (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length) hftT2
    [MaxContactReduction.strictTransformAtLength
      (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length) H']
    S.boundary.length hsncF0'
  rw [MaxContactCoverData.reduceAlongHypersurface_eq_appendLowerDimReduction, MaxContactCoverData.reduceAlongHypersurface_eq_appendLowerDimReduction, hLen]
  have D := (key S.boundary.length le_rfl).toStrictPullbackBlowupSeq
  have hdimF : (MaxContactCoverData.derivedTriple S (separateBoundaryOfFamily hinv T A S S.boundary.length) hftS2
      [MaxContactReduction.strictTransformAtLength (separateBoundaryOfFamily hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    le_trans (dim_derivedTriple_le_dim hstar S hV (separateBoundaryOfFamily hinv T A S S.boundary.length) hftS2
      [MaxContactReduction.strictTransformAtLength (separateBoundaryOfFamily hinv T A S S.boundary.length) H]
      S.boundary.length) hdimS
  have hVcF2 := isAdmissible_derivedTriple_pullbackTriple hinImpl S q hV'
    (separateBoundaryOfFamily hinv T A S S.boundary.length)
    (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length) D
    (isLocallyNoetherian_schemeAt hstar S hV (separateBoundaryOfFamily hinv T A S S.boundary.length))
    (isLocallyNoetherian_schemeAt hstar (LowerDimReductionPullback.pullbackTriple S q) hV'
      (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length))
    hftS2 hftT2
    [MaxContactReduction.strictTransformAtLength (separateBoundaryOfFamily hinv T A S S.boundary.length) H]
    S.boundary.length hVcF
  have hdimF' : (MaxContactCoverData.derivedTriple (LowerDimReductionPullback.pullbackTriple S q)
      (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length) hftT2
      (LowerDimReductionPullback.comapBoundaryPullback S q (separateBoundaryOfFamily hinv T A S S.boundary.length)
        (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length) D
        [MaxContactReduction.strictTransformAtLength (separateBoundaryOfFamily hinv T A S S.boundary.length) H])
      S.boundary.length).dim ≤ T.dim :=
    le_trans (dim_derivedTriple_le_dim hstar (LowerDimReductionPullback.pullbackTriple S q) hV'
      (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length) hftT2 _
      S.boundary.length) hdim'
  have hfinalImpl := LowerDimReductionPullback.nonempty_strictPullback_appendLowerDimReduction S q
      (separateBoundaryOfFamily hinv T A S S.boundary.length)
      (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length) D hstar hinv T P A B 0
      (hspec 0) (fun S' _ i => A i S') (fun _ _ _ => rfl)
      [MaxContactReduction.strictTransformAtLength (separateBoundaryOfFamily hinv T A S S.boundary.length) H]
      S.boundary.length
      hftS2 hftT2 hV hV.one_le_mult hO
      (isLocallyNoetherian_schemeAt hstar S hV (separateBoundaryOfFamily hinv T A S S.boundary.length)) hV' hO'
      (isLocallyNoetherian_schemeAt hstar (LowerDimReductionPullback.pullbackTriple S q) hV'
        (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length))
      hdimF (hmono _ _ hdimF hPdimT) hVcF (by simp)
      (orderAtLeastLocus_inter_support_eq_empty_of_boundarySeparated S (separateBoundaryOfFamily hinv T A S S.boundary.length) S.boundary.length hTS.1)
      hdimF' (hmono _ _ hdimF' hPdimT) hVcF2 (by simp)
      (orderAtLeastLocus_inter_support_eq_empty_of_boundarySeparated (LowerDimReductionPullback.pullbackTriple S q)
        (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length) S.boundary.length
        hTS'.1)
  have hMaxContactS := isMaxContactHypersurface_strictTransformAtLength hstar S hV hO H hH
    (separateBoundaryOfFamily hinv T A S S.boundary.length) hftS2
  have hMaxContactT := isMaxContactHypersurface_strictTransformAtLength hstar (LowerDimReductionPullback.pullbackTriple S q) hV' hO' H' hHImpl
    (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length) hftT2
  have hMaxContactComap := isMaxContactHypersurface_comap_lastMap hAdm hstar S hV q
    (separateBoundaryOfFamily hinv T A S S.boundary.length)
    (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length) D hftS2 hftT2
    (MaxContactReduction.strictTransformAtLength (separateBoundaryOfFamily hinv T A S S.boundary.length) H) hMaxContactS
    [MaxContactReduction.strictTransformAtLength (separateBoundaryOfFamily hinv T A S S.boundary.length) H]
    S.boundary.length hVcF
  have he := isomorphic_appendLowerDimReduction_of_isMaxContactHypersurface hstar hinImpl hMC hinv P hmono A B hspec T hPdimT
    (LowerDimReductionPullback.pullbackTriple S q) hV' hO' hdim'
    (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length) hftT2 S.boundary.length
    ((MaxContactReduction.strictTransformAtLength (separateBoundaryOfFamily hinv T A S S.boundary.length) H).comap D.lastMap)
    (MaxContactReduction.strictTransformAtLength
      (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length) H')
    hVcF2 hVcF' hMaxContactComap hMaxContactT
    (orderAtLeastLocus_inter_support_eq_empty_of_boundarySeparated (LowerDimReductionPullback.pullbackTriple S q)
      (separateBoundaryOfFamily hinv T A (LowerDimReductionPullback.pullbackTriple S q) S.boundary.length) S.boundary.length hTS'.1)
  exact hfinalImpl.elim fun D' => IsStrictPullbackBlowupSeq.of_isomorphic_pullback D'.isStrictPullback he

end BoundarySeparationBaseChange

end FunctorialResolution

end
