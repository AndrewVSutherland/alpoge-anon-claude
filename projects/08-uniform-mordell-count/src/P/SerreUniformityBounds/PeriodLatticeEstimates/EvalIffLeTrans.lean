module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.EvalIffLogCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairLatticeTheory

open Real

namespace PrimeEvalIffCondition

theorem powLeEvalIff (d p : ℕ) {h : ℝ} (hh : 0 ≤ h) : (10 : ℝ) ^ 8 ≤ evalIff d h p := by
  unfold evalIff
  have hp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  have : 0 ≤ (10 : ℝ) ^ 4 * d * (h + Real.log p + 1) := by positivity
  linarith

end PrimeEvalIffCondition

theorem evalIffLeTrans : PrimeEvalIffCondition := by
  intro p d h _ hh hlt
  have h8Impl := PrimeEvalIffCondition.powLeEvalIff d p (h := h) hh
  have h2 : (2 : ℝ) ≤ evalIff d h p := le_trans (by norm_num) h8Impl
  have hpowImpl : evalIff d h p ≤ evalIff d h p ^ 30 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hp : (2 : ℝ) < p := by linarith
  refine ⟨?_, h2⟩
  have : 2 < p := by exact_mod_cast hp
  omega

end Corollaries.EllipticTranscendence.PeriodPairLatticeTheory
