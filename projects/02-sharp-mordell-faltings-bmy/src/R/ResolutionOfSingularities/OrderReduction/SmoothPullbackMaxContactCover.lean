import Mathlib
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateDivisorSmoothness
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossingsAddHypersurface
import R.ResolutionOfSingularities.DerivativeIdeals.DerivativeIdealSheaf
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.StrictTransforms.MaxContactStrictTransform
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.OrderReduction.TunedSheafBasic
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.TunedMarkedBlowupSeq
import R.ResolutionOfSingularities.StrictTransforms.OrderUnderStalkIsomorphism
import R.ResolutionOfSingularities.OrderReduction.MaxContactGeometryHypotheses
import R.ResolutionOfSingularities.OrderReduction.MaxContactCoverPieces
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderAtLevelLe
import R.ResolutionOfSingularities.OrderReduction.MaxContactCover
import R.ResolutionOfSingularities.OrderReduction.MaxContactCoverProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedSequenceTransforms
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace OrderReduction

def ValidPullbackAlongSmooth : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.objSpec = q → (T.pullbackAlong Y q h).IsAdmissibleImpl

theorem validPullbackAlongSmooth_iff :
    ValidPullbackAlongSmooth.{u} ↔
      ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → ∀ (Y : Scheme.{u})
        (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
        h ≫ T.objSpec = q → (T.pullbackAlong Y q h).IsAdmissibleImpl :=
  Iff.rfl

theorem OrderReductionHypotheses_2.validPullbackAlongSmooth (ci : OrderReductionHypotheses_2.{u}) :
    ValidPullbackAlongSmooth.{u} :=
  ci.valid_pullbackAlong

end OrderReduction

namespace MaxContactCoverData

private theorem support_pow_subset_2 {X : Scheme.{u}} (I : X.IdealSheafData) (s : ℕ) :
    ((I ^ s).support : Set ↥X) ⊆ (I.support : Set ↥X) := by
  intro x hx
  simp only [SetLike.mem_coe] at hx ⊢
  rw [mem_support_iff_stalkIdeal_ne_top] at hx ⊢
  intro hI
  refine hx ?_
  rw [stalkIdeal_pow, hI, Ideal.top_pow]

private theorem prod_map_range_pow_ite_eq_pow {X : Scheme.{u}} (A : ℕ → X.IdealSheafData) (n s : ℕ) :
    (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range (n + 1))).prod = A n ^ s := by
  have h1 : (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range n)).prod = 1 := by
    refine List.prod_eq_one ?_
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [if_neg (Nat.ne_of_lt hj), pow_zero]
  rw [List.range_succ, List.map_append, List.prod_append, h1, one_mul]
  simp

private theorem exists_le_and_pow_le_tunedSheaf (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m s : ℕ) (hm : 1 ≤ m) :
    ∃ J : X.IdealSheafData, I ≤ J ∧ J ^ s ≤ tunedSheaf k p I m s := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨derivIdealSheafIterate k p n I, le_derivIdealSheafIterate k p n I, ?_⟩
  have h0 : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0))
      = (n + 1 - n) * (if n = n then s else 0) := by
    refine Finset.sum_eq_single n (fun b _ hb => by simp [hb]) (fun h => ?_)
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h
  have hsum : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0)) = s := by
    rw [h0, if_pos rfl, Nat.add_sub_cancel_left, one_mul]
  have hc : s ≤ ∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0) := hsum.ge
  have h := prod_pow_derivIdealSheafIterate_le_tunedSheaf k p I (n + 1) s
    (fun j => if j = n then s else 0) hc
  rw [prod_map_range_pow_ite_eq_pow] at h
  exact h

theorem balancedTunedIdeal_eq_balancedTunedSheaf (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    [AlgebraicGeometry.LocallyOfFiniteType T.objSpec] :
    schemeIdealSheafData T hvImpl = FunctorialResolution.balancedTunedSheaf T.base T.objSpec T.ideal T.mult :=
  rfl

theorem nonzeroOnComponents_balancedTunedIdeal (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    NonzeroOnComponents (schemeIdealSheafData T hvImpl) := by
  have := hvImpl.locallyOfFiniteType
  obtain ⟨J, hIJ, hJImpl⟩ :=
    exists_le_and_pow_le_tunedSheaf T.base T.objSpec T.ideal T.mult (tuningExponent T.mult) hvImpl.one_le_mult
  have hle : J ^ tuningExponent T.mult ≤ schemeIdealSheafData T hvImpl := by
    rw [balancedTunedIdeal_eq_balancedTunedSheaf T hvImpl, balancedTunedSheaf_eq]
    exact hJImpl
  have hnz := hvImpl.nonzeroOnComponents
  rw [nonzeroOnComponents_iff] at hnz ⊢
  intro C hC hsub
  refine hnz C hC ?_
  intro x hx
  have h1 := hsub hx
  have h2 := SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hle) h1
  have h3 := support_pow_subset_2 J (tuningExponent T.mult) h2
  exact SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hIJ) h3

theorem orderAt_balancedTunedIdeal_le_tunedMult (htf : TunedSheafProperties.{u}) (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (hordImpl : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) (x : ↥T.scheme) :
    orderAt (schemeIdealSheafData T hvImpl) x ≤ ((tunedMult T : ℕ) : ℕ∞) := by
  have := hvImpl.locallyOfFiniteType
  have := hvImpl.charZero
  have := hvImpl.smooth
  by_cases hemp : orderAtLeastLocus T.ideal T.mult = ∅
  · have htop : schemeIdealSheafData T hvImpl = ⊤ := by
      rw [balancedTunedIdeal_eq_balancedTunedSheaf T hvImpl]
      exact balancedTunedSheaf_eq_top_of_orderAtLeastLocus_eq_empty T.base T.objSpec T.ideal hvImpl.one_le_mult hemp
    rw [htop, orderAt_top]
    simp
  · have hmax : MaxOrderEq T.ideal T.mult :=
      ⟨(orderLE_iff T.ideal T.mult).2 hordImpl, Set.nonempty_iff_ne_empty.2 hemp⟩
    have hLE := htf.coSupport_tunedSheaf_eq_and_orderLE.orderLE T.base T.scheme T.objSpec
      T.ideal T.mult hvImpl.one_le_mult hmax (tuningExponent T.mult) (one_le_tuningExponent T.mult)
    rw [orderLE_iff] at hLE
    have h2 : schemeIdealSheafData T hvImpl = tunedSheaf T.base T.objSpec T.ideal T.mult (tuningExponent T.mult) := by
      rw [balancedTunedIdeal_eq_balancedTunedSheaf T hvImpl, balancedTunedSheaf_eq]
    rw [h2]
    exact hLE x

theorem isAdmissible_coverTriple_of_validPullbackAlongSmooth (hpb : OrderReduction.ValidPullbackAlongSmooth.{u})
    (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (hgood : MaxContactReduction.IsMaxContactCover T (chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
      (schemeIdealSheafData T hvImpl) (tunedMult T)) :
    (coverTriple T hvImpl).IsAdmissibleImpl := by
  have hvt := MaxContactOpenCover.isAdmissible_tunedTriple T hvImpl (nonzeroOnComponents_balancedTunedIdeal T hvImpl)
  have hqc := MaxContactOpenCover.quasiCompact_coverMap_comp_structureMorphism T hvImpl hgood
  rw [MaxContactOpenCover.coverTriple_eq_tunedTriple_pullbackAlong T hvImpl]
  exact @hpb (MaxContactOpenCover.tunedTriple_2 T hvImpl) hvt (chosenCoverData T hvImpl).disjointUnionImpl
    (coverMapImpl T hvImpl ≫ T.objSpec) (coverMapImpl T hvImpl) (MaxContactCoverData.instSmoothCoverMap T hvImpl) hqc rfl

theorem isSmoothDivisor_coverMaxContactIdeal (orderReductionValidPullbackAlong : OrderReduction.ValidPullbackAlongSmooth.{u})
    (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (hgood : MaxContactReduction.IsMaxContactCover T (chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
      (schemeIdealSheafData T hvImpl) (tunedMult T)) :
    IsSmoothDivisor (coverTriple T hvImpl).objSpec (coverMaxContactIdeal T hvImpl) := by
  refine FunctorialResolution.isSmoothDivisor_of_locally_coordIdeal (coverMaxContactIdeal T hvImpl) ?_
  intro x
  obtain ⟨U, hxU, m, c, a, labelingInjective, hnone, hsome⟩ :=
    (MaxContactCoverGeometry.inStrictNormalCrossingPositionAt_of_isMaxContactCover T hvImpl hgood x).exists_etaleChart
  refine ⟨U, hxU, m, c, ?_⟩
  rcases ha : a 0 with _ | t
  · exact Or.inl (hnone 0 (by simp) ha)
  · exact Or.inr ⟨t, hsome 0 (by simp) t ha⟩

end MaxContactCoverData

namespace OrderReduction

theorem maxContactCoverProperties_of_tunedSheafProperties (htf : TunedSheafProperties.{u}) (hdim : DimensionNonincreasingAlongBlowups.{u})
    (hpb : ValidPullbackAlongSmooth.{u}) : MaxContactCoverProperties.{u} := by
  refine
    { strictTransform_admissible := ?_
      coSupport_le_preimage := ?_
      schemeDim_level_le := ?_
      exists_goodCover := ?_
      hasSNCWith_cons := ?_
      valid_level := ?_
      orderAt_level_le := ?_
      krullDimSuccLeDim := ?_
      coverTriple_valid := ?_
      coverContact_admissible := ?_
      coverContact_snc := ?_
      tuning := htf }
  · intro k _ _ P P₁ p _ _ _ π _ Z E hZImpl hπ A A₁ μ hμ hordA hsupp htrImpl H hH
    exact FunctorialResolution.isMaxContactHypersurface_strictTransform_of_orderAt_le k p π Z E hZImpl hπ A A₁ μ hμ hordA
      hsupp htrImpl H hH
  · intro X X₁ π Z hπ A A₁ μ htrImpl hsupp
    exact FunctorialResolution.OrderLocusBlowup.orderAtLeastLocus_subset_preimage_of_isBlowupAlongIdealSheaf π Z hπ A A₁ μ htrImpl hsupp
  · intro T hT s i hi
    exact hdim T hT s i hi
  · intro T hvImpl hordImpl
    exact MaxContactOpenCover.exists_isMaxContactCover T hvImpl (MaxContactCoverData.orderAt_balancedTunedIdeal_le_tunedMult htf T hvImpl hordImpl)
  · intro k _ P p _ Z H N idealInProof_84 hsnc hZN hHZ
    exact FunctorialResolution.hasStrictNormalCrossingsWith_cons_of_le p Z H N hsnc hZN hHZ
  · intro T hT s i hi
    exact MarkedIdealWithBoundary.IsAdmissibleImpl.existsLogCard effectiveCartierSupportContainsNoComponent hT s i hi
  · intro T hT hordImpl s i hi x
    exact FunctorialResolution.orderAt_level_le T hT hordImpl s i hi x
  · intro T hvImpl
    exact MaxContactOpenCover.krullDimSuccLeDim T hvImpl
  · intro T hvImpl hOrderAtLeMult_2 hgood
    exact MaxContactCoverData.isAdmissible_coverTriple_of_validPullbackAlongSmooth hpb T hvImpl hgood
  · intro T hvImpl hgood _
    exact MaxContactCoverGeometry.isMaxContactHypersurface_coverMaxContactIdeal_2 T hvImpl hgood
  · intro T hvImpl hgood
    exact MaxContactCoverGeometry.inStrictNormalCrossingPosition_of_isMaxContactCover T hvImpl hgood
      (MaxContactCoverData.isSmoothDivisor_coverMaxContactIdeal hpb T hvImpl hgood)

theorem maxContactCoverProperties_2 (htf : TunedSheafProperties.{u}) (hdim : DimensionNonincreasingAlongBlowups.{u})
    (ci : OrderReductionHypotheses_2.{u}) : MaxContactCoverProperties.{u} :=
  maxContactCoverProperties_of_tunedSheafProperties htf hdim (OrderReductionHypotheses_2.validPullbackAlongSmooth ci)

end OrderReduction

end FunctorialResolution

end
