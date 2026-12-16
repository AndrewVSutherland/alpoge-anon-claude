module

public import P.ResidueGeometry.PrimeErrorTerms.PrimesResSubmoduleErrData
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Count

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition

abbrev leCeilPrimes (b : ℕ) (J : ℝ) : ℕ := ⌈Real.log J ^ b⌉₊

theorem logLePow_6 (k : ℕ) {s : ℝ} (hs : 0 < s) : ∀ᶠ J : ℝ in atTop, Real.log J ^ k ≤ J ^ s := by
  have key := (isLittleO_log_rpow_rpow_atTop k hs).bound one_pos
  filter_upwards [key, eventually_ge_atTop 0] with J hJImpl hJ0Impl
  simp only [Real.rpow_natCast, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hJ0Impl s)] at hJImpl
  exact (le_abs_self _).trans hJImpl

theorem tendstoGtLog_17 (k : ℕ) : Tendsto (fun J : ℝ => Real.log J ^ k / J) atTop (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero

theorem tendstoGtLog_14 : Tendsto (fun J : ℝ => (Real.log J)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop

theorem tendstoSubringMembership : Tendsto subringMembership atTop (𝓝 0) := by
  have h2 := tendstoGtLog_14.pow 2
  rw [zero_pow two_ne_zero] at h2
  exact h2

variable {b : ℕ} {J : ℝ}

theorem tendstoGtLog_6 (hb : b ≠ 0) : Tendsto (fun J : ℝ => Real.log J ^ b) atTop atTop :=
  (tendsto_pow_atTop hb).comp Real.tendsto_log_atTop

theorem logBound_17 : Real.log J ^ b ≤ leCeilPrimes b J := Nat.le_ceil (Real.log J ^ b)

theorem oneLePowLogBoundLe (h : 3 ≤ Real.log J) : (1 : ℝ) ≤ leCeilPrimes b J :=
  le_trans (one_le_pow₀ (by linarith)) logBound_17

theorem logBound_87 (h : 3 ≤ Real.log J) : leCeilPrimes b J ≤ Real.log J ^ (b + 1) := by
  have h1 : (1 : ℝ) ≤ Real.log J ^ b := one_le_pow₀ (by linarith)
  have h2 : (leCeilPrimes b J : ℝ) < Real.log J ^ b + 1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : Real.log J ^ b + 1 ≤ Real.log J ^ b * Real.log J := by nlinarith
  rw [pow_succ]
  linarith

theorem tendstoGtAtTop_51 (hb : b ≠ 0) (m : ℕ) {f : ℝ → ℝ} {κ : ℝ}
    (h : ∀ᶠ J in atTop, |f J - κ * (Real.log J ^ b) ^ m| ≤ 3 * subringMembership J * (Real.log J ^ b) ^ m) :
    Tendsto (fun J => f J / (leCeilPrimes b J : ℝ) ^ m) atTop (𝓝 κ) := by
  have hpos : ∀ᶠ J in atTop, 0 < Real.log J ^ b := (tendstoGtLog_6 hb).eventually_gt_atTop 0
  have hL : Tendsto (fun J => f J / (Real.log J ^ b) ^ m) atTop (𝓝 κ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h3 : Tendsto (fun J => 3 * subringMembership J) atTop (𝓝 0) := by simpa using tendstoSubringMembership.const_mul 3
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h3
    filter_upwards [h, hpos] with J hJImpl hJ0Impl
    have hm : 0 < (Real.log J ^ b) ^ m := pow_pos hJ0Impl m
    rw [Real.dist_eq, div_sub' hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm, mul_comm _ κ]
    exact hJImpl
  have hr : Tendsto (fun J => ((leCeilPrimes b J : ℝ) / Real.log J ^ b) ^ m) atTop (𝓝 1) := by
    simpa using (tendsto_nat_ceil_div_atTop.comp (tendstoGtLog_6 hb)).pow m
  have hq := hL.div hr one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [hpos] with J hJ0Impl
  simp only [Pi.div_apply]
  rw [div_pow, div_div_div_cancel_right₀ (pow_pos hJ0Impl m).ne']

end ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition
