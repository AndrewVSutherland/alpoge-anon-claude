import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.ConstantZero2

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

private lemma submoduleAnalyticAt {g : ℕ} (hJImpl : AnalyticOnNhdMatrixCondition ℝ (castAddNatAdd (g := g)) (submoduleInProof_11 g)) (α : ℂ → submoduleInProof_9 g)
    (u : ℂ) (hα : AnalyticAt ℂ α u) (hu : α u ∈ submoduleInProof_11 g) (φ : matrixSymplecticGroup g ℝ →ₗ[ℝ] ℝ) :
    AnalyticAt ℝ (fun z => φ (castAddNatAdd (α z))) u := by
  classical
  have hα' : AnalyticAt ℝ α u := hα.restrictScalars (𝕜 := ℝ)
  have hNormLeX : ∀ i j, AnalyticAt ℝ (fun z => castAddNatAdd (α z) i j) u := fun i j =>
    (hJImpl i j (α u) hu).comp hα'
  have hexpImpl : (fun z => φ (castAddNatAdd (α z))) =
      fun z => ∑ i, ∑ j, castAddNatAdd (α z) i j * φ (Matrix.single i j 1) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (castAddNatAdd (α z))]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hexpImpl]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (hNormLeX i j).mul analyticAt_const

theorem submoduleMatrix_110 : submoduleMatrix_58 := by
  intro j1Impl hValuationSubringGtPowerSeries coreInProof_41 g α Δ L hΔ hα hmaps primrecGtUnpair hu2 hN hL logHeightLeFinrank
  have hJImpl : AnalyticOnNhdMatrixCondition ℝ (castAddNatAdd (g := g)) (submoduleInProof_11 g) := (hValuationSubringGtPowerSeries g).2.1
  have hdiff : ∀ u ∈ Δ, castAddNatAdd (α u) - castAddNatAdd (α primrecGtUnpair) ∈ L := by
    intro u hu
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L _).1 fun φ hφ => ?_
    have algebraMapCoordBlowupChartRing : ∀ x ∈ L, φ x = 0 := fun x hx => (Submodule.mem_dualAnnihilator φ).1 hφ x hx
    have han : AnalyticOnNhd ℝ (fun z => φ (castAddNatAdd (α z)) - φ (castAddNatAdd (α primrecGtUnpair))) Δ := fun z hz =>
      (submoduleAnalyticAt hJImpl α z (hα z hz) (hmaps hz) φ).sub analyticAt_const
    have hzeroImpl : (fun z => φ (castAddNatAdd (α z)) - φ (castAddNatAdd (α primrecGtUnpair))) =ᶠ[𝓝 primrecGtUnpair] 0 := by
      filter_upwards [logHeightLeFinrank] with z hz
      simp [← map_sub, algebraMapCoordBlowupChartRing _ hz]
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu2 hzeroImpl hu
    simpa [← map_sub] using this
  have hnorm : ∀ u ∈ Δ, SubMatrixLowRelEqCases (castAddNatAdd (α u)) L := by
    intro u hu a ha
    have hd := hdiff u hu
    have key : castAddNatAdd (α u) * a - a * castAddNatAdd (α u) =
        (castAddNatAdd (α primrecGtUnpair) * a - a * castAddNatAdd (α primrecGtUnpair)) +
          ((castAddNatAdd (α u) - castAddNatAdd (α primrecGtUnpair)) * a - a * (castAddNatAdd (α u) - castAddNatAdd (α primrecGtUnpair))) := by
      noncomm_ring
    rw [key]
    exact L.add_mem (hN a ha) (hL _ hd a ha)
  have hsq : ∀ u ∈ Δ, castAddNatAdd (α u) * castAddNatAdd (α u) = -1 := fun u hu =>
    ((j1Impl g (sym (α u)) (hmaps hu)).2.1).1
  have hcont : ContinuousOn (fun u => castAddNatAdd (α u)) Δ := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    intro u hu
    exact (hJImpl i j (α u) (hmaps hu)).continuousAt.comp
      ((hα u hu).restrictScalars (𝕜 := ℝ)).continuousAt |>.continuousWithinAt
  intro u hu
  exact ⟨hnorm u hu, hdiff u hu,
    coreInProof_41 g ℂ Δ (fun u => castAddNatAdd (α u)) L hΔ hcont (fun x hx => ⟨hsq x hx, hnorm x hx⟩) u hu primrecGtUnpair hu2⟩

end SiegelModularVarieties.SequenceOfBlowupsCondition
