module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLeSum
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog2
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem integralIdentityEqDist_4 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m q : ℕ) [NeZero q] (a : MeasurableBddAboveCarrier L) (X : MixedSampleSpace → expIdentity E.w.D q), E.MatrixPosCardBitsData m a q → IsUniformLocal X →
      E.S.integralIdentity (E.S.isUnitIffEval (E.A • E.ℛ.fractionRingAlgebraMap a q X)) = 0 ∧ dist (E.S.isUnitIffEval (E.A • E.ℛ.fractionRingAlgebraMap a q X)) L2Point.o ≤ E.A * E.Z ^ 2 := by
  obtain ⟨c, hc⟩ := powBoundInProof_44 (L := L)
  refine ⟨c, fun E hE m q _ a X elimSym_2 hX => ⟨(E.S.surjectiveIffValuation.integralIdentityIdentity (E.A • E.ℛ.fractionRingAlgebraMap a q X) 0).2.1, ?_⟩⟩
  have h1 := hc E hE m q a X elimSym_2 hX
  have hZImpl : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have h0 := valueNonneg (E.ℛ.fractionRingAlgebraMap a q X)
  have hn : radius (E.ℛ.fractionRingAlgebraMap a q X) ≤ E.Z := by nlinarith
  have hc' : radius (E.ℛ.fractionRingAlgebraMap a q X).shiftByNegFirstMoment ≤ radius (E.ℛ.fractionRingAlgebraMap a q X) := by
    have h2 := L2Filtration.powIdentity_3 (by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact E.w.W.mass) (E.ℛ.fractionRingAlgebraMap a q X)
    have h3 := valueNonneg (E.ℛ.fractionRingAlgebraMap a q X).shiftByNegFirstMoment
    nlinarith [sq_nonneg (E.ℛ.fractionRingAlgebraMap a q X).firstMoment]
  calc dist (E.S.isUnitIffEval (E.A • E.ℛ.fractionRingAlgebraMap a q X)) L2Point.o = radius (E.A • E.ℛ.fractionRingAlgebraMap a q X).shiftByNegFirstMoment :=
        E.S.surjectiveIffValuation.distIdentity_5 _
    _ = E.A * radius (E.ℛ.fractionRingAlgebraMap a q X).shiftByNegFirstMoment := by rw [L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3]
    _ ≤ E.A * E.Z := mul_le_mul_of_nonneg_left (hc'.trans hn) E.A.2
    _ ≤ E.A * E.Z ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) E.A.2

theorem integralIdentityEqDist (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r₀ q : ℕ) [NeZero q] (g : MvPolynomialSubringCondition L) (X : MixedSampleSpace → expIdentity E.w.D q) (n : E.S.X), 1 ≤ m → (r₀ : ℝ) ≤ E.Z ^ 3 →
      (∀ τ j, g τ j ≤ m) →
      (∀ x y : (L ≃ₐ[ℚ] L) × ℕ, g x.1 x.2 ≠ 0 → g y.1 y.2 ≠ 0 → E.logInProof_8 x = E.logInProof_8 y → x = y) →
      (∀ V, E.univRange g V ≤ r₀) → E.MatrixPosCardBitsData m (E.idealInclusion g) q → E.NumberFieldCloseLogHeightSetupData m r₀ q → IsUniformLocal X → E.S.integralIdentity n = 0 →
      dist n L2Point.o ≤ E.A * E.Z ^ 2 →
      ∑ τ, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ j (g τ j))) q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion g) q X) n := by
  intro k
  obtain ⟨c, hc⟩ := distLeSum_6 hH k
  refine ⟨c, fun E hE m r₀ q _ g X n hm hr hg huniq topInProof_65 elimSym_2 hCardBound_12 hX hvol hdist => ?_⟩
  classical
  have hIdealInclusionIdentity_22 : ∀ f : MvPolynomialSubringCondition L, E.coneAckMembershipNe (fun τ j k => if k < f τ j then 1 else 0) = E.idealInclusion f := by
    intro f
    funext τ k μ
    simp only [LocalResolutionData.coneAckMembershipNe, LocalResolutionData.idealInclusion]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hzeroImpl : ∀ f : MvPolynomialSubringCondition L, (∀ τ, ∀ j < E.intermediateFieldAlgebraicClosure, f τ j = 0) → E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion f) q X) n = 0 := by
    intro f hf
    have e : E.idealInclusion f = 0 := by
      funext τ k μ
      simp only [LocalResolutionData.idealInclusion, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hf τ j (Finset.mem_range.1 hj)]
      simp
    rw [e, E.ℛ.zero]
    exact E.S.surjectiveIffValuation.boundedDegreeMvPolynomial_7 n
  set v : PrimesResLargeErrData L := fun τ j k => if k < g τ j then 1 else 0 with hvImpl
  have hpvImpl : E.coneAckMembershipNe v = E.idealInclusion g := hIdealInclusionIdentity_22 g
  have hu := hc E hE m r₀ q v g X n hm elimSym_2.2.2.1 elimSym_2.2.1 hr hg (by rw [hpvImpl]; exact elimSym_2.2.2.2.1)
    (fun τ j μ => by rw [hpvImpl]) topInProof_65 elimSym_2.2.2.2.2 hCardBound_12 hX hvol hdist
  rw [hpvImpl] at hu
  refine le_trans (sub_le_sub_right ?_ _) hu
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (g := E.logInProof_8) (t := E.kernelInProof)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_le_sum fun V _ => ?_
  set gVImpl : MvPolynomialSubringCondition L := fun τ j => if E.logInProof_8 (τ, j) = V then g τ j else 0 with hgV
  have hres : E.logInProof_41 v V = fun τ j k => if k < gVImpl τ j then 1 else 0 := by
    funext τ j k
    simp only [LocalResolutionData.logInProof_41, hvImpl, hgV]
    by_cases hV : E.logInProof_8 (τ, j) = V
    · rw [if_pos hV, if_pos hV]
    · rw [if_neg hV, if_neg hV, if_neg (Nat.not_lt_zero k)]
  rw [hres, hIdealInclusionIdentity_22]
  by_cases hex : ∃ x ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter (fun x => E.logInProof_8 x = V), g x.1 x.2 ≠ 0
  · obtain ⟨x₀, hx₀, hValueNeZero_49⟩ := hex
    have hMemFilterIdentity_2 : E.logInProof_8 x₀ = V := (Finset.mem_filter.1 hx₀).2
    have honeImpl : gVImpl = artinLSeriesLocalResolutionData x₀.1 x₀.2 (g x₀.1 x₀.2) := by
      funext τ j
      simp only [hgV, artinLSeriesLocalResolutionData]
      by_cases hNotLtIdentity_2 : (τ, j) = x₀
      · subst hNotLtIdentity_2
        simp [hMemFilterIdentity_2]
      · have hn : ¬ (τ = x₀.1 ∧ j = x₀.2) := fun h => hNotLtIdentity_2 (Prod.ext h.1 h.2)
        rw [if_neg hn]
        split_ifs with hV
        · by_contra hNeInProof
          exact hNotLtIdentity_2 (huniq (τ, j) x₀ hNeInProof hValueNeZero_49 (hV.trans hMemFilterIdentity_2.symm))
        · rfl
    rw [Finset.sum_eq_single x₀, honeImpl]
    · intro x hx hNeInProof
      have hgx : g x.1 x.2 = 0 := by
        by_contra h
        exact hNeInProof (huniq x x₀ h hValueNeZero_49 ((Finset.mem_filter.1 hx).2.trans hMemFilterIdentity_2.symm))
      rw [hgx]
      exact hzeroImpl _ fun τ j _ => by simp [artinLSeriesLocalResolutionData]
    · intro h
      exact absurd hx₀ h
  · push_neg at hex
    rw [hzeroImpl gVImpl ?_]
    · refine Finset.sum_nonpos fun x hx => ?_
      rw [hex x hx]
      exact (hzeroImpl _ fun τ j _ => by simp [artinLSeriesLocalResolutionData]).le
    · intro τ j hj
      simp only [hgV]
      split_ifs with hV
      · exact hex (τ, j) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, hV⟩)
      · rfl

end ArtinLSeries.LocalResolutionData

end
