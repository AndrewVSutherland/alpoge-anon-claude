module

public import P.ArtinLFunctions.TestFunctionApproximation.RangeTarget
public import P.ArtinLFunctions.TestFunctionApproximation.TargetDiv
public import P.ArtinLFunctions.TestFunctionApproximation.RangeTargetLeLog
public import P.ArtinLFunctions.TestFunctionApproximation.EVariationOnLeENNReal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace ArtinLSeries.IntervalIntegralEVariationOnTheory

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem measurableLeLog {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (hValueNonneg_26 : 0 < Δ) (hLe_59 : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    Measurable (fun u => rangeTarget γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) ∧
      (∀ u, |rangeTarget γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤ 4) ∧
      ∫ u in (0 : ℝ)..T, |rangeTarget γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤
        8 * (1 + |γ|) * Δ * (1 + logInProof_27 u0 T) ∧
      BoundedVariationOn (fun u => rangeTarget γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 T) ∧
      (eVariationOn (fun u => rangeTarget γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 T)).toReal ≤ 20 * (1 + |γ|) * (1 + logInProof_27 u0 T) := by
  have hT : 0 ≤ T := le_trans (by positivity) hRT
  have hValueEqZero_27 : 0 < u0 := by linarith
  have hM : 0 ≤ logInProof_27 u0 T :=
    mul_nonneg hValueEqZero_27.le (Real.log_nonneg (by have := div_nonneg hT hValueEqZero_27.le; linarith))
  have hV := IccAddIccCompEVariationOnLeTheory.eVariationOnLeENNReal_2 (γ := γ) hψ hu0 hValueNonneg_26 hLe_59 hRT hTR τ
  refine ⟨(NormExpIMulOfRealSubOneLeMonoFunTheory.measurableInProof_15 γ ψ u0 T Δ R τ).sub
      (NormExpIMulOfRealSubOneLeMonoFunTheory.measurableTarget γ ψ u0 T τ), fun u => ?_,
    IntegralMonoOnOfLeIooMonoFunTheory.rangeTargetLeLog (γ := γ) hψ hu0 hValueNonneg_26 hLe_59 hRT hTR τ,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hV⟩
  obtain ⟨h1, h2⟩ := NormExpIMulOfRealSubOneLeMonoFunTheory.valueNonneg_146 (γ := γ) hψ hValueEqZero_27 T hValueNonneg_26 R τ u
  obtain ⟨h3, -, h4⟩ := NormExpIMulOfRealSubOneLeMonoFunTheory.targetNonneg (γ := γ) hψ hValueEqZero_27 T τ u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem targetIdentity {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T : ℝ} (hu0 : 0 < u0)
    (hT : 0 ≤ T) (τ : G) :
    Measurable (target γ ψ u0 T τ) ∧
      (∀ u, 0 ≤ target γ ψ u0 T τ u ∧ target γ ψ u0 T τ u ≤ 2 * (u0 / (u0 + max u 0))) ∧
      (∀ u, u ∉ Set.Icc 0 T → target γ ψ u0 T τ u = 0) ∧
      ∫ u in (0 : ℝ)..T, target γ ψ u0 T τ u ≤ 2 * logInProof_27 u0 T := by
  refine ⟨NormExpIMulOfRealSubOneLeMonoFunTheory.measurableTarget γ ψ u0 T τ, fun u => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := NormExpIMulOfRealSubOneLeMonoFunTheory.targetNonneg (γ := γ) hψ hu0 T τ u
    exact ⟨h1, h2⟩
  · unfold target
    exact if_neg hu
  · have hcont : ContinuousOn (fun u : ℝ => 2 * (u0 / (u0 + u))) (Set.uIcc 0 T) := by
      intro u hu
      rw [Set.uIcc_of_le hT] at hu
      have : u0 + u ≠ 0 := by linarith [hu.1]
      fun_prop (disch := assumption)
    have hmono : (∫ u in (0 : ℝ)..T, target γ ψ u0 T τ u) ≤
        ∫ u in (0 : ℝ)..T, 2 * (u0 / (u0 + u)) :=
      intervalIntegral.integral_mono_on hT
        (NormExpIMulOfRealSubOneLeMonoFunTheory.intervalIntegrableTarget (γ := γ) hψ hu0 T τ 0 T) hcont.intervalIntegrable
        fun u hu => by
          have := (NormExpIMulOfRealSubOneLeMonoFunTheory.targetNonneg (γ := γ) hψ hu0 T τ u).2.1
          rwa [max_eq_left hu.1] at this
    have hcalc : ∫ u in (0 : ℝ)..T, 2 * (u0 / (u0 + u)) = 2 * logInProof_27 u0 T := by
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) u0, add_zero,
        integral_inv_of_pos hu0 (by linarith)]
      unfold logInProof_27
      congr 2
      field_simp
    linarith

end ArtinLSeries.IntervalIntegralEVariationOnTheory
