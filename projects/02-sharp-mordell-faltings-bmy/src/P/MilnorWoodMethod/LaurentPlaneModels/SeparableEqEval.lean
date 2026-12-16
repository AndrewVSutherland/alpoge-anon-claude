import P.MilnorWoodMethod.LaurentPlaneModels.ExistsLift

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem separableEqEval (cl : CardInjectiveSupportMonomialPrimes) (ratFuncEqTop : IsAdmissibleCoeffConditionCondition) (fa : MvPolynomialDenCondition) {g k : ℕ} (d : ℕ) {C : ℂ → MvPolynomialPolynomialConstBallData ℂ g} {r : ℝ}
    (hr : (0 : ℂ) ∈ ball 0 r) (hd : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hvImpl : ∀ s ∈ ball (0 : ℂ) r, (C s).cardLeDistBound = (C 0).cardLeDistBound ∧ (C s).IsAdmissibleImpl) (hk₀ : 0 < k) (hk : 2 * g ≤ k) (a : Fin k → ℂ)
    (h : Fin k → (C 0).ring) : ∃ (χ E : ℂ × ℂ → ℂ) (P : Fin k → Fin k → ℂ × ℂ → ℂ) (H : ℂ → Fin k → ℂ⸨X⸩),
      (∀ z : ℂ × ℂ, z.1 ∈ ball (0 : ℂ) r → AnalyticAt ℂ χ z ∧ AnalyticAt ℂ E z ∧ ∀ i j, AnalyticAt ℂ (P i j) z) ∧
      (∀ i, H 0 i = (h i).1) ∧ ∀ s ∈ ball (0 : ℂ) r, (∀ i, H s i ∈ (C s).ring) ∧
        ∀ (φ f : (C s).ring) (h' : Fin k → (C s).ring) (u : ComputableIrreducibleCondition k d), φ.1 = shift (C s) k a →
          f.1 = (C s).f (k + 1) → (∀ i, (h' i).1 = H s i) → CoeffConditionCondition φ f u → ∀ T, (u.F T).Separable →
            cardEqT φ h' T = (orderEqLeadingCoeff u.2).eval T * χ (s, T) ^ 2 ∧ E (s, T) ≠ 0 ∧
              ∀ x ∈ pts φ T, ∀ i, E (s, T) * x (h' i) = ∑ j, P i j (s, T) * x f ^ (j : ℕ) := by
  classical
  obtain ⟨C₀, φ₀, f₀, h₀, hC₀, hφ, hf, hLinearIndependentSmulIdentity, hmf, hh, hmapImpl, hzeroImpl⟩ := exists_liftImpl cl fa hr hd hvImpl hk a h
  obtain ⟨c, -, hc⟩ := ratFuncEqTop g k d hk₀
  obtain ⟨I, E, P, hI⟩ := hc _ C₀ φ₀ f₀ h₀ hC₀ hφ hf hLinearIndependentSmulIdentity hmf hh
  obtain ⟨subfieldOneMem, hIMembership, hBall_22⟩ := analyticAtEqEval_3 I
  obtain ⟨etaleCoordinates_4, hGE, hEtaleCoordinates⟩ := analyticAtEqEval_3 E
  choose GP errInProof_16 hAsIdealEqIsPrime using fun i j => analyticAtEqEval_3 (P i j)
  refine ⟨fun z => c * subfieldOneMem z, etaleCoordinates_4, GP,
    fun s i => if hs : s ∈ ball (0 : ℂ) r then (h₀ i).map (subalgebraMetric ⟨s, hs⟩) else 0,
    fun z hz => ⟨analyticAt_const.mul (hIMembership z hz), hGE z hz, fun i j => errInProof_16 i j z hz⟩,
    fun i => (dite_eq_left hr).trans (hzeroImpl i), fun s hs => ?_⟩
  obtain ⟨hC, hasCompactSupportInProof_6, hfsImpl⟩ := hmapImpl ⟨s, hs⟩
  have hIs := hI (subalgebraMetric ⟨s, hs⟩)
  have hmem := ((cl g _ C₀ hC₀).2.2.2.2 ℂ (subalgebraMetric ⟨s, hs⟩)).2
  rw [hC] at hIs hmem
  simp only [dite_eq_left hs]
  refine ⟨fun i => hmem _ (hh i), fun φ f h' u e₁ e₂ e₃ hu T hT => ?_⟩
  simp only [hBall_22 ⟨s, hs⟩, hEtaleCoordinates ⟨s, hs⟩, fun i j => hAsIdealEqIsPrime i j ⟨s, hs⟩]
  exact hIs φ f h' u (e₁.trans hasCompactSupportInProof_6.symm) (e₂.trans hfsImpl.symm) e₃ hu T hT

end Arithmetic.MilnorWood.PointedCurveAlgebra
