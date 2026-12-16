module
public import P.DiophantineApplications.LocalHeightEstimates.AbsoluteValueIsNonarchimedean

@[expose] public section

namespace Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent

namespace MaxCondition_6

theorem maxLeAdd_7 {Ω Ω' e Δ Δ' : ℝ} (h : Ω + e ≤ Δ) (h' : Ω' + e ≤ Δ') (hΔ : 0 ≤ Δ) (hValueNeZero_15 : 0 ≤ Δ') :
    max 0 (Ω - Ω') ≤ Δ + Δ' - Ω' - e :=
  max_le (by linarith) (by linarith)

end MaxCondition_6

theorem maxSumLeSum : MaxCondition_6 := by
  intro W _ wt Ω Ω' e Δ Δ' A hwt _ isSymmInProof_34 h h' hΔ hValueNeZero_15 hA
  have hle : ∑ w, wt w * max 0 (Ω w - Ω' w) ≤ ∑ w, wt w * (Δ w + Δ' w - Ω' w - e w) :=
    Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (MaxCondition_6.maxLeAdd_7 (h w) (h' w) (hΔ w) (hValueNeZero_15 w)) (hwt w)
  have hsplit : ∑ w, wt w * (Δ w + Δ' w - Ω' w - e w) =
      ∑ w, wt w * Δ w + ∑ w, wt w * Δ' w - ∑ w, wt w * Ω' w - ∑ w, wt w * e w := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

end Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent
