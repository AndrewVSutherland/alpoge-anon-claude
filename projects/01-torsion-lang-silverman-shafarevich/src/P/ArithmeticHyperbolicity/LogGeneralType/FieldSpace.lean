import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.LogGeneralType.ContinuousMapProjIcc
import P.ArithmeticHyperbolicity.LogGeneralType.XEqLipschitzOnWith
import P.ArithmeticHyperbolicity.LogGeneralType.AnalyticAt
import P.ArithmeticHyperbolicity.LogGeneralType.NormLtHasDerivAt
import P.ArithmeticHyperbolicity.LogGeneralType.DerivationMvPolynomial

namespace Arithmetic.Hyperbolic.Log

theorem fieldSpace : ArithmeticHyperbolicCondition_46 := by
  intro hC N n C T
  set T₁ : ℝ := |T| + 1 with hT₁
  have hField_2 : 0 < T₁ := by positivity
  obtain ⟨ρ, hρ, X, hX⟩ := PrimeMvPolynomialCondition.xEqLipschitzOnWith C.field T₁ hField_2
  have han : ∀ (y : Space N) (c : Space C.R), ‖y‖ < T₁ → ‖c‖ < ρ → AnalyticAt ℂ X (y, c) :=
    fun y c hy hc => NormFderivLeOfLipschitzOnOneSubOfTheory.analyticAtInProof_43 C.field T₁ ρ X hX y c hy hc
  obtain ⟨hinit, hderImpl⟩ := SmulIntegralCompMulLeftIooMemNhdsTheory.normLtHasDerivAt C.field T₁ ρ hρ X hX han
  set one : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
  set E : Space N × Space C.R → Space N := fun p l => X p l one with hE
  have hAnalyticAtEqBy_7 : ∀ (y : Space N) (c : Space C.R), ‖y‖ < T₁ → ‖c‖ < ρ → AnalyticAt ℂ E (y, c) := by
    intro y c hy hc
    rw [analyticAt_pi_iff]
    intro l
    exact ((ContinuousMap.evalCLM ℂ one).comp (ContinuousLinearMap.proj l)).analyticAt _ |>.comp (han y c hy hc)
  refine ⟨ρ / 8, by positivity, E, fun y hy => ?_⟩
  have hy₁ : ‖y‖ < T₁ := by rw [hT₁]; linarith [le_abs_self T]
  have hE0 : E (y, 0) = y := hinit y hy₁
  refine ⟨hE0, fun c => ?_, fun c hc => ?_⟩
  · have h1 := hderImpl y c 0 hy₁ (by simpa using half_pos hρ)
    have h2 : HasDerivAt (fun s : ℂ => E (y, s • c)) (fderiv ℂ E (y, 0) (0, (1 : ℂ) • c)) 0 := by
      have hd : HasFDerivAt E (fderiv ℂ E (y, 0)) (y, 0) :=
        ((hAnalyticAtEqBy_7 y 0 hy₁ (by simpa using hρ)).differentiableAt).hasFDerivAt
      have hl : HasDerivAt (fun s : ℂ => (y, s • c)) ((0 : Space N), (1 : ℂ) • c) 0 :=
        (hasDerivAt_const (0 : ℂ) y).prodMk ((hasDerivAt_id (0 : ℂ)).smul_const c)
      exact hd.comp_hasDerivAt_of_eq (x := (0 : ℂ)) hl (by simp)
    have h3 := h2.unique h1
    simp only [one_smul, zero_smul] at h3
    rw [h3]
    exact congrArg (fun z => sumEqRange C.field z c) (by simpa using hE0)
  · have hCBound_4 : ‖c‖ ≤ ρ / 8 := by simpa using hc
    have hc' : ‖c‖ < ρ := by linarith
    have hg : ∀ t ∈ Metric.ball (0    : ℂ) 3,
        HasDerivAt (fun t : ℂ => E (y, t • c)) (sumEqRange C.field (E (y, t • c)) c) t := by
      intro t ht
      have subIff_4 : ‖t‖ < 3 := by simpa using ht
      have : ‖t • c‖ < ρ / 2 := by
        rw [norm_smul]
        calc ‖t‖ * ‖c‖ ≤ 3 * (ρ / 8) := by
              apply mul_le_mul subIff_4.le hCBound_4 (norm_nonneg _) (by norm_num)
          _ < ρ / 2 := by linarith
      exact hderImpl y c t hy₁ this
    have hg0 : E (y, (0 : ℂ) • c) = y := by simpa using hE0
    have hg1 : E (y, (1 : ℂ) • c) = E (y, c) := by simp
    refine ⟨hAnalyticAtEqBy_7 y c hy₁ hc', fun hptImpl => ?_, fun hinImpl => ?_⟩
    · have := TaylorSeriesEqOnBallHPQTheory.insertMembership hC C c (fun t : ℂ => E (y, t • c)) hg (by rw [hg0]; exact hptImpl)
      rwa [hg1] at this
    · have := TaylorSeriesEqOnBallHPQTheory.insertMembership_3 hC C c (fun t : ℂ => E (y, t • c)) hg (by rw [hg0]; exact hinImpl)
      rwa [hg1] at this

end Arithmetic.Hyperbolic.Log
