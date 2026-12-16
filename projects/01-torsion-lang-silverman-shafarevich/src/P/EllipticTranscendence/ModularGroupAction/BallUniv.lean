import Mathlib
import P.EllipticTranscendence.ModularGroupAction.ArithmeticActionIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.P

open Filter Topology UpperHalfPlane Metric DistZeroRightEventuallyNhdsIffTheory
open scoped MatrixGroups Modular

theorem ballUniv_2 (hJ1 : LamAlgebraicNumbersCondition) (hJ2 : NumberFieldIsCMCondition) (modularGroup : ModelSpecCondition) : ModelSpecCondition_2 := by
  classical
  intro n V ⟨i, hi⟩
  obtain ⟨Y, BbImpl, hModularGroup_11, hModularGroup_5, hModularGroup_9, -⟩ := modularGroup.2 n V i hi
  choose hMvPowerSeries_11 hAevalIdentity_38 FInProof modularGroup_7 modularGroup_6 modularGroup_8 modularGroup_5 using modularGroup.1 n V i hi
  let U : ℂ → Set ℂ := fun z0 => if h : z0 ∈ HsInProof then ball z0 (hMvPowerSeries_11 z0 h) else Set.univ
  let K : Set ℂ := UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain Y
  have hK : IsCompact K :=
    (ModularGroup.isCompact_truncatedFundamentalDomain Y).image UpperHalfPlane.continuous_coe
  have fderivInProof_22 : K ⊆ HsInProof := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  obtain ⟨t, htKImpl, hcov⟩ := hK.elim_nhds_subcover U (fun z0 hz0Impl => by
    have h := fderivInProof_22 hz0Impl
    simp only [U, dif_pos h]
    exact ball_mem_nhds z0 (hAevalIdentity_38 z0 h))
  let KerIsOfFinAddOrderRangeKerData : ℂ → Set (cardCharZero n) := fun z0 => if h : z0 ∈ HsInProof then FInProof z0 h else ∅
  refine ⟨BbImpl ∪ ⋃ z0 ∈ t, KerIsOfFinAddOrderRangeKerData z0, ?_, ?_, ⋃ z0 ∈ t, {x | x ∈ V.V ∧ x i = upperHalfPlaneOfComplex z0}, ?_, ?_⟩
  · refine hModularGroup_11.union (t.finite_toSet.biUnion fun z0 _ => ?_)
    simp only [KerIsOfFinAddOrderRangeKerData]
    split_ifs with h
    exacts [modularGroup_7 z0 h, Set.finite_empty]
  · intro β hβ
    rcases hβ with hβ | hβ
    · exact (hModularGroup_5 β hβ).1
    · simp only [Set.mem_iUnion] at hβ
      obtain ⟨z0, -, hβ⟩ := hβ
      simp only [KerIsOfFinAddOrderRangeKerData] at hβ
      split_ifs at hβ with h
      · exact modularGroup_6 z0 h β hβ
      · exact absurd hβ (Set.notMem_empty _)
  · exact t.finite_toSet.biUnion fun z0 _ => V.fibre i hi (upperHalfPlaneOfComplex z0)
  · intro x hx
    obtain ⟨mvPowerSeriesConstantCoeff_5, inlInProof_57⟩ := hJ2 (x i)
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd mvPowerSeriesConstantCoeff_5
    have hτ : discriminantInProof (g • mvPowerSeriesConstantCoeff_5) = x i := by rw [(hJ1.2.1 g mvPowerSeriesConstantCoeff_5).1, inlInProof_57]
    let z : Fin n → ℂ := fun k =>
      if k = i then ((g • mvPowerSeriesConstantCoeff_5 : ℍ) : ℂ) else ((Classical.choose (hJ2 (x k)) : ℍ) : ℂ)
    have hHsizeIdentity_2 : ∀ k, z k ∈ HsInProof := by
      intro k
      simp only [z]
      split_ifs
      exacts [(g • mvPowerSeriesConstantCoeff_5).im_pos, (Classical.choose (hJ2 (x k))).im_pos]
    have iooCarrier_5 : ballInProof z = x := by
      funext k
      simp only [ballInProof, z]
      split_ifs with hk
      · subst hk
        rw [unfoldUpperHalfPlaneEq, hτ]
      · rw [unfoldUpperHalfPlaneEq, Classical.choose_spec (hJ2 (x k))]
    have hzi : z i = ((g • mvPowerSeriesConstantCoeff_5 : ℍ) : ℂ) := by simp [z]
    have hxV : ballInProof z ∈ V.V := iooCarrier_5 ▸ hx
    have key : ∀ β : cardCharZero n, ∀ u ∈ R, ∀ γ : Fin n → SL(2, ℤ), z = arithmeticActionImpl γ (β.β u) →
        x ∈ ballInProof '' (β.β '' R) := by
      intro β u hu γ h
      refine ⟨β.β u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← iooCarrier_5, h, arithmeticActionIdentity_47 hJ1 γ (fun k => ltOfLtOfLeMem β (rInclusion hu) k)]
    by_cases hY : Y < (g • mvPowerSeriesConstantCoeff_5).im
    · obtain ⟨β, hβ, u, hu, γ, -, h⟩ := hModularGroup_9 z hHsizeIdentity_2 hxV (by rw [hzi]; exact hY)
      exact Or.inr (Set.mem_biUnion (Or.inl hβ) (key β u hu γ h))
    · have hFixingSubgroupMembership : ((g • mvPowerSeriesConstantCoeff_5 : ℍ) : ℂ) ∈ K := ⟨g • mvPowerSeriesConstantCoeff_5, ⟨hg, not_lt.mp hY⟩, rfl⟩
      have h0 := hcov hFixingSubgroupMembership
      simp only [Set.mem_iUnion] at h0
      obtain ⟨z0, hModularGroup_7, hz0Impl⟩ := h0
      have hModularGroup_2 := fderivInProof_22 (htKImpl z0 hModularGroup_7)
      simp only [U, dif_pos hModularGroup_2] at hz0Impl
      by_cases heq : ((g • mvPowerSeriesConstantCoeff_5 : ℍ) : ℂ) = z0
      · left
        exact Set.mem_biUnion hModularGroup_7 ⟨hx, by rw [← heq, unfoldUpperHalfPlaneEq, hτ]⟩
      · have h1 : 0 < ‖z i - z0‖ := by
          rw [hzi]
          exact norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        have h2 : ‖z i - z0‖ < hMvPowerSeries_11 z0 hModularGroup_2 := by
          rw [hzi, ← dist_eq_norm]
          exact hz0Impl
        obtain ⟨β, hβ, u, hu, γ, -, h⟩ := modularGroup_8 z0 hModularGroup_2 z hHsizeIdentity_2 hxV h1 h2
        refine Or.inr (Set.mem_biUnion (Or.inr ?_) (key β u hu γ h))
        exact Set.mem_biUnion hModularGroup_7 (by simp only [KerIsOfFinAddOrderRangeKerData, dif_pos hModularGroup_2]; exact hβ)

end JInvariantUnlikelyIntersections.P
