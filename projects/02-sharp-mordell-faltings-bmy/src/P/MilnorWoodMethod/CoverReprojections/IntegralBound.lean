import P.MilnorWoodMethod.CoverReprojections.MvPolynomialGt

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

variable {X : Type} {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {F G : X → ℝ≥0∞}

theorem ordIdentity (h : EqOn F G U.Ω) : U.eNNRealLeMetric F = U.eNNRealLeMetric G :=
  lintegral_congr fun _ => tsum_congr fun x => h x.2.1

theorem lintegralCongrAeFilterUpwardsEq {N : Set X} (hN : volume (U.p '' N) = 0) (h : EqOn F G (U.Ω \ N)) :
    U.eNNRealLeMetric F = U.eNNRealLeMetric G := by
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ξ hξ
  exact tsum_congr fun x => h ⟨x.2.1, fun hx => hξ ⟨x, hx, x.2.2⟩⟩

theorem integralIdentity_35 {S : Set (Space n)} {σ : Space n → X} (hS : MeasurableSet S)
    (hσ : ∀ ξ ∈ S, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (hF : ∀ x ∈ U.Ω, x ∉ σ '' S → F x = 0) :
    U.eNNRealLeMetric F = ∫⁻ ξ in S, F (σ ξ) := by
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun ξ => ?_
  by_cases hξ : ξ ∈ S
  · rw [indicator_of_mem hξ, tsum_eq_single (⟨σ ξ, hσ ξ hξ⟩ : U.detLogIff ξ)]
    rintro ⟨x, hx, hp⟩ hNeInProof
    refine hF x hx ?_
    rintro ⟨ζ, hζ, rfl⟩
    obtain rfl : ζ = ξ := (hσ ζ hζ).2.symm.trans hp
    exact hNeInProof rfl
  · rw [indicator_of_notMem hξ]
    refine ENNReal.tsum_eq_zero.2 ?_
    rintro ⟨x, hx, hp⟩
    refine hF x hx ?_
    rintro ⟨ζ, hζ, rfl⟩
    obtain rfl : ζ = ξ := (hσ ζ hζ).2.symm.trans hp
    exact hξ hζ

theorem integralBound_9 {S : Set (Space n)} {σ : Space n → X} (hS : MeasurableSet S)
    (hσ : ∀ ξ ∈ S, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (F : X → ℝ≥0∞) : ∫⁻ ξ in S, F (σ ξ) ≤ U.eNNRealLeMetric F := by
  rw [← lintegral_indicator hS]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : ξ ∈ S
  · rw [indicator_of_mem hξ]
    exact ENNReal.le_tsum (f := fun x : U.detLogIff ξ => F x) ⟨σ ξ, hσ ξ hξ⟩
  · simp [indicator_of_notMem hξ]

end Arithmetic.MilnorWood.BranchedCoverAnalysis
