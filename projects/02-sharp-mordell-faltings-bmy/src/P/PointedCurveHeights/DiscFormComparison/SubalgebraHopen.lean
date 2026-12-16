import P.PointedCurveHeights.DiscFormComparison.BaseChange
import P.PointedCurveHeights.DiscFormComparison.PolynomialMvPolynomial
import P.PointedCurveHeights.DiscFormComparison.TendstoGtCoeff
import P.PointedCurveHeights.DiscFormComparison.DifferentiableOnUpdate
import P.PointedCurveHeights.DiscFormComparison.FMemSubalgebra

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace Arithmetic.MilnorWood.DiscFormComparison

open Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsHomogeneousIsSmoothFormCondition SummableIntIffSummableNatAndNegSumTheory
open MetricBallTheory.SubalgebraIsIntegralCondition.CoeffOrderTopNeDistZeroLeftTheory MetricBallTheory.SubalgebraIsIntegralCondition.DistZeroLeftSingleZeroOneTheory

private def subalgebraInProof_103 (s : ℂ) : subalgebraInProof_44 →ₐ[ℂ] ℂ :=
  if h : s ≠ 0 ∧ ‖s‖ < 1 then polynomialMvPolynomial_19 s h.1 h.2 else polynomialMvPolynomial_19 (1 / 2) (by norm_num) (by norm_num)

private lemma subalgebraEqDerivation {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1 \ {0}) (y : subalgebraInProof_44) :
    subalgebraInProof_103 s y = derivationInProof_2 y.1 s := by
  have h : s ≠ 0 ∧ ‖s‖ < 1 := ⟨hs.2, mem_ball_zero_iff.mp hs.1⟩
  simp [subalgebraInProof_103, h.1, h.2, derivationIdentity_14]

theorem subalgebraHopen : SubalgebraIsIntegralCondition := by
  refine ⟨subalgebraInProof_44, subalgebraInProof_103, fun f hf => summableIntIffSummableNatAndNeg f hf,
    fun f hf ⟨c, hc, hc0, hcf⟩ => fMemSubalgebra_2 hf hc hc0 hcf, fun f => ?_⟩
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  refine ⟨fun s hs => ?_, ?_, fun rEqZero => ?_, fun hneg => ?_⟩
  · rw [subalgebraEqDerivation hs]
    exact (f.2 s hs.2 (mem_ball_zero_iff.mp hs.1)).of_norm.hasSum
  · refine ⟨⟨LaurentSeries.derivative ℂ f.1, fun s hs hs1 => DerivZpowDifferentiableAtZpowTheory.summableGtLaurentSeries f.2 hs hs1⟩,
      rfl, fun s hs => ?_⟩
    rw [subalgebraEqDerivation hs]
    have hd := DerivZpowDifferentiableAtZpowTheory.hasDerivAtGtCoeff f.2 hs.2 (mem_ball_zero_iff.mp hs.1)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hs] with t ht
    exact subalgebraEqDerivation ht f
  · have hNeInProof : f.1 ≠ 0 := fun h => rEqZero (Subtype.ext h)
    refine (ballEqCountable f.2 hNeInProof).mono ?_
    rintro s ⟨hs, hs0⟩
    refine ⟨hs, ?_⟩
    rw [← subalgebraEqDerivation hs f]
    exact hs0
  · refine (differentiableOnUpdate f.2 hneg).congr fun s hs => ?_
    by_cases h0 : s = 0
    · subst h0
      simp
    · rw [Function.update_of_ne h0, Function.update_of_ne h0]
      exact subalgebraEqDerivation ⟨hs, h0⟩ f

end Arithmetic.MilnorWood.DiscFormComparison
