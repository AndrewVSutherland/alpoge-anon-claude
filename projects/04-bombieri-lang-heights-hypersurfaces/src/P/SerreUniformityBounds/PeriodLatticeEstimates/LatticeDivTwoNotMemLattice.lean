module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionCondition
public import P.SerreUniformityBounds.PeriodLatticeEstimates.WeierstrassPNeZero
public import P.SerreUniformityBounds.PeriodLatticeEstimates.SumInvPowLeExp

@[expose] public section

namespace Corollaries.EllipticTranscendence

theorem latticeDivTwoNotMemLattice_2 : PeriodPairWeierstrassPCondition := by
  intro Λ
  have ha : Λ.ω₂ / 2 ∉ Λ.lattice := Λ.ω₂_div_two_notMem_lattice
  have h2aImpl : 2 * (Λ.ω₂ / 2) ∈ Λ.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Λ.ω₂_mem_lattice
  have hvalImpl : 6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2 = 6 * Λ.sumInvPow (Λ.ω₂ / 2) 4 := by
    rw [← ContDiffAtIsLocalMinOfDerivDerivTheory.derivEqWeierstrassP Λ _ ha,
      HasFPowerSeriesOnBallWeierstrassTheory.derivEqSumInvPow Λ _ ha]
  refine ⟨ContDiffAtIsLocalMinOfDerivDerivTheory.weierstrassPNeZero Λ ha h2aImpl, fun ht => ?_⟩
  have hb := HasFPowerSeriesOnBallWeierstrassTheory.sumInvPowLeExp Λ ht
  set t := |(Λ.ω₂ / Λ.ω₁).im| with htdef
  rw [hvalImpl, norm_mul, neg_mul]
  set A := (‖Λ.ω₁‖ ^ 4)⁻¹ with hA
  set X := Real.exp (-(Real.pi * t)) with hX
  set E := Real.exp (-(2 * Real.pi * t)) with hE
  have hA0Impl : 0 ≤ A := by positivity
  have hClosedBallMembership : 0 ≤ X := (Real.exp_pos _).le
  have hEle : E ≤ 1 / 20 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) HasFPowerSeriesOnBallWeierstrassTheory.expBound_76
    nlinarith [Real.pi_pos]
  have hY : (1 - E)⁻¹ ≤ 20 / 19 := by
    have hpos : 0 < 1 - E := by linarith
    have h1 : (1 - E)⁻¹ * (1 - E) = 1 := inv_mul_cancel₀ hpos.ne'
    have h0 : 0 ≤ (1 - E)⁻¹ := inv_nonneg.mpr hpos.le
    nlinarith
  have hY0Impl : 0 ≤ (1 - E)⁻¹ := inv_nonneg.mpr (by linarith)
  have hP : Real.pi ^ 4 ≤ 99 := by
    have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 4
    norm_num at this
    linarith
  have hP0 : 0 ≤ Real.pi ^ 4 := by positivity
  have key : 160 / 3 * Real.pi ^ 4 * (1 - E)⁻¹ ≤ 10 ^ 4 := by
    have := mul_le_mul hP hY hY0Impl (by norm_num)
    nlinarith
  have hnorm : ‖(6 : ℂ)‖ = 6 := by norm_num
  rw [hnorm]
  calc 6 * ‖Λ.sumInvPow (Λ.ω₂ / 2) 4‖ ≤ 6 * (A * (40 / 9 * Real.pi ^ 4) * (2 * (X * (1 - E)⁻¹))) := by
        linarith
    _ = A * X * (160 / 3 * Real.pi ^ 4 * (1 - E)⁻¹) := by ring
    _ ≤ A * X * 10 ^ 4 := mul_le_mul_of_nonneg_left key (mul_nonneg hA0Impl hClosedBallMembership)
    _ = 10 ^ 4 / ‖Λ.ω₁‖ ^ 4 * X := by rw [hA, div_eq_mul_inv]; ring

end Corollaries.EllipticTranscendence
