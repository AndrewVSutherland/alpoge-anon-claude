import P.PureShimuraBounds.PolydiscPointCounting.AnalyticOnNhdTail
import P.PureShimuraBounds.PolydiscPointCounting.FwdDiffPeel
set_option autoImplicit false
namespace PureShimuraBounds.PolydiscPointCounting.ZeroPowLeOneDerivAddConstTheory

theorem degreeEqPow : SubmoduleCardCondition_2 := fun _ L f B hf hb => totalDegreeLeMvPolynomial_3 L f B hf hb

theorem ackMembership : SubringPullCondition_2 := fun n K => by
  obtain ⟨m0, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := logBound_20 n K
  obtain ⟨p, h1, h2, h3⟩ := normLeDeriv n K (dNotMemAdjoin m0) m1 prodEqMul maxLeMaxRightMap modelInProof
  refine ⟨p, h1, h2, fun g B hd h0 hb z hz hr => ?_⟩
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hb 0 (by simp) (by simp; positivity))
  have hq : ((((n + K + 9) ^ 2) ^ (n + K + 9) ^ 2 : ℕ) : ℝ) ^ 13 ≤ (iteratedTower 3 (n + K + 9) : ℕ) := by
    rw [← Nat.cast_pow, Nat.cast_le]; exact ackBound (by omega)
  obtain ⟨h4, h5⟩ := h3 g B hd.differentiableOn h0 hb z hz hr
  exact ⟨h4.trans (mul_le_mul_of_nonneg_right hq hB),
    h5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hB) (Real.exp_pos _).le)⟩

end PureShimuraBounds.PolydiscPointCounting.ZeroPowLeOneDerivAddConstTheory
