import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.AnalyticOrderNatAtCore
import P.ClassFieldTheory.ExplicitFormulaBounds.PowIdentity
import P.ClassFieldTheory.ExplicitFormulaBounds.NormBound
import P.ClassFieldTheory.ExplicitFormulaBounds.IntegralEqMul2
import P.ClassFieldTheory.ExplicitFormulaBounds.SumLeMul2
import P.ClassFieldTheory.ExplicitFormulaBounds.HasSumGtLogDeriv

namespace DeductionImpl
namespace Core
namespace IsCompactContDiffCondition

open Complex Filter Topology MeasureTheory

private lemma powEqMul_74 (a : ℝ) (ha : 0 ≤ a) : a ^ ((3 : ℝ) / 2) = a * √a := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' ha (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

private noncomputable def dualNumberModel (r k : ℕ) (t : ℝ) : ℂ :=
  (1 / ((k : ℂ) + 1) - 2 / (2 * (k : ℂ) + (2 + t * I + r))) / 2

private noncomputable def submoduleInProof_51 (x : ℝ) (r k : ℕ) (t : ℝ) : ℂ :=
  dualNumberModel r k t * coreInProof_7 x (2 + t * I)

private noncomputable def traceEnd (x : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (x ^ 3 + 9 * x) * ((((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * (√(1 + |t|) / (1 + t ^ 2)))

private lemma normLePow_46 (r : ℕ) (hr : r ≤ 1) (k : ℕ) (t : ℝ) :
    ‖dualNumberModel r k t‖ ≤ (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * √(1 + |t|) := by
  set z : ℂ := 2 * (k : ℂ) + (2 + t * I + r) with hz
  have hreImpl : z.re = 2 * (k : ℝ) + 2 + r := by simp [hz]; ring
  have himImpl : z.im = t := by simp [hz]
  have hMulNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hrrImpl : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have hz0Impl : z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hreImpl] at this
    simp at this
    linarith
  have hk0Impl : (k : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have heq : dualNumberModel r k t = ((r : ℂ) + t * I) / (2 * ((k : ℂ) + 1) * z) := by
    unfold dualNumberModel
    rw [← hz]
    field_simp
    rw [hz]
    ring
  have hnk : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hnum : ‖(r : ℂ) + t * I‖ ≤ 1 + |t| := by
    calc ‖(r : ℂ) + t * I‖ ≤ ‖(r : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = r + |t| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast]
      _ ≤ 1 + |t| := by linarith
  have hn2 : ‖z‖ ^ 2 = (2 * (k : ℝ) + 2 + r) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hreImpl, himImpl]; ring
  rw [heq, norm_div, norm_mul, norm_mul, hnk, Complex.norm_two,
    powEqMul_74 _ (by positivity)]
  set a : ℝ := (k : ℝ) + 1 with ha
  set u : ℝ := |t| with hu
  have ha1Impl : 1 ≤ a := by rw [ha]; linarith
  have hu0 : 0 ≤ u := abs_nonneg t
  have ht2Impl : t ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  set p : ℝ := √(1 + u) with hp
  set q : ℝ := √a with hq
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hq2Impl : q ^ 2 = a := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  have hq0Impl : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have hn0Impl : 0 < ‖z‖ := norm_pos_iff.mpr hz0Impl
  have hnorm : 0 ≤ ‖(r : ℂ) + t * I‖ := norm_nonneg _
  have hpq : p * q ≤ 2 * ‖z‖ := by
    have h1 : (p * q) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
      rw [mul_pow, mul_pow, hp2, hq2Impl, hn2, ht2Impl]
      nlinarith [sq_nonneg (u - a)]
    nlinarith [mul_pos hp0 hq0Impl]
  rw [div_le_iff₀ (by positivity)]
  calc ‖(r : ℂ) + t * I‖ ≤ p ^ 2 := by rw [hp2]; exact hnum
    _ ≤ (a * q)⁻¹ * p * (2 * a * ‖z‖) := by
      rw [show (a * q)⁻¹ * p * (2 * a * ‖z‖) = p * (2 * ‖z‖) / q by field_simp]
      rw [le_div_iff₀ hq0Impl]
      nlinarith [mul_le_mul_of_nonneg_left hpq hp0.le]

private lemma integrableGtPow_6 : Integrable (fun t : ℝ => √(1 + |t|) / (1 + t ^ 2)) := by
  refine Integrable.mono' (g := fun t : ℝ => 2 * (1 + ‖t‖) ^ (-((3 : ℝ) / 2)))
    ((integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)).const_mul 2)
    ((Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)).aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs t, Real.rpow_neg (by positivity), powEqMul_74 _ (by positivity),
    Real.norm_of_nonneg (by positivity)]
  set u : ℝ := |t| with hu
  have hu0 : 0 ≤ u := abs_nonneg t
  have ht2Impl : t ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  rw [ht2Impl]
  set p : ℝ := √(1 + u) with hp
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (u - 1)]

private lemma addIdentity_716 (x : ℝ) (r k : ℕ) (t : ℝ) :
    submoduleInProof_51 x r k t = (1 / (2 * ((k : ℂ) + 1))) * coreInProof_7 x (2 + t * I) -
      coreInProof_7 x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := by
  have h1 : (2 : ℂ) + t * I - (-(2 * (k : ℂ) + r)) = 2 * (k : ℂ) + (2 + t * I + r) := by ring
  rw [h1, show (1 : ℂ) / (2 * ((k : ℂ) + 1)) = 1 / ((k : ℂ) + 1) / 2 by rw [div_div, mul_comm]]
  unfold submoduleInProof_51 dualNumberModel
  ring

private lemma addStrictBound_19 (r k : ℕ) : (-(2 * (k : ℂ) + r)).re < 2 := by
  have hMulNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hrrImpl : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  simp
  linarith

private lemma integrableInProof_18 (x : ℝ) (hx : 2 ≤ x) (r k : ℕ) : Integrable (submoduleInProof_51 x r k) := by
  have : submoduleInProof_51 x r k = fun t : ℝ => (1 / (2 * ((k : ℂ) + 1))) * coreInProof_7 x (2 + t * I) -
      coreInProof_7 x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := funext (addIdentity_716 x r k)
  rw [this]
  exact ((integrableGtAdd x hx).const_mul _).sub
    (integrableGtAdd_2 x hx _ (addStrictBound_19 r k))

private lemma integralEqAdd_2 (x : ℝ) (hx : 2 ≤ x) (r k : ℕ) :
    ∫ t, submoduleInProof_51 x r k t = -(2 * Real.pi) * coreInProof_7 x (-(2 * (k : ℂ) + r)) := by
  have : submoduleInProof_51 x r k = fun t : ℝ => (1 / (2 * ((k : ℂ) + 1))) * coreInProof_7 x (2 + t * I) -
      coreInProof_7 x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := funext (addIdentity_716 x r k)
  rw [this, integral_sub ((integrableGtAdd x hx).const_mul _)
    (integrableGtAdd_2 x hx _ (addStrictBound_19 r k)), integral_const_mul,
    integralEqZero_4 x hx, integralEqMul_2 x hx _ (addStrictBound_19 r k)]
  ring

private lemma normLeTraceEnd (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) (k : ℕ) (t : ℝ) :
    ‖submoduleInProof_51 x r k t‖ ≤ traceEnd x k t := by
  unfold submoduleInProof_51 traceEnd
  calc ‖dualNumberModel r k t * coreInProof_7 x (2 + t * I)‖ = ‖dualNumberModel r k t‖ * ‖coreInProof_7 x (2 + t * I)‖ := norm_mul _ _
    _ ≤ ((((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * √(1 + |t|)) * ((x ^ 3 + 9 * x) / (1 + t ^ 2)) :=
      mul_le_mul (normLePow_46 r hr k t) (normLePow_7 x hx t) (norm_nonneg _)
        (by positivity)
    _ = _ := by ring

private lemma summableGtPow_17 :
    Summable (fun k : ℕ => (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma summableGtTraceEnd (x : ℝ) (t : ℝ) : Summable (fun k => traceEnd x k t) := by
  unfold traceEnd
  exact (summableGtPow_17.mul_right _).mul_left _

private lemma integrableGtTraceEnd (x : ℝ) : Integrable (fun t => ∑' k, traceEnd x k t) := by
  have : (fun t => ∑' k, traceEnd x k t) = fun t => ((x ^ 3 + 9 * x) *
      ∑' k : ℕ, (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) * (√(1 + |t|) / (1 + t ^ 2)) := by
    funext t
    unfold traceEnd
    rw [tsum_mul_left, tsum_mul_right]
    ring
  rw [this]
  exact integrableGtPow_6.const_mul _

private lemma hasSumGtLogDeriv_2 (x : ℝ) (r : ℕ) (t : ℝ) :
    HasSum (fun k => submoduleInProof_51 x r k t) ((logDeriv Gammaℝ (2 + t * I + r) + (Real.log Real.pi : ℂ) / 2 +
      (Real.eulerMascheroniConstant : ℂ) / 2) * coreInProof_7 x (2 + t * I)) := by
  have hreImpl : 0 < (2 + t * I + (r : ℂ)).re := by
    have hrrImpl : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    simp
    linarith
  exact (DigammaEulerMascheroniConstantTheory.hasSumGtLogDeriv _ hreImpl).mul_right _

private lemma coneEqSum (x : ℝ) (r : ℕ) (t : ℝ) :
    logDeriv Gammaℝ (2 + t * I + r) * coreInProof_7 x (2 + t * I) = ∑' k, submoduleInProof_51 x r k t -
      ((Real.log Real.pi : ℂ) / 2 + (Real.eulerMascheroniConstant : ℂ) / 2) * coreInProof_7 x (2 + t * I) := by
  rw [(hasSumGtLogDeriv_2 x r t).tsum_eq]
  ring

private lemma integrableGtSum_2 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Integrable (fun t => ∑' k, submoduleInProof_51 x r k t) := by
  refine Integrable.mono' (integrableGtTraceEnd x) ?_ (ae_of_all _ fun t => ?_)
  · exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun n t => ∑ k ∈ Finset.range n, submoduleInProof_51 x r k t)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (integrableInProof_18 x hx r k).1)
      (ae_of_all _ fun t => (hasSumGtLogDeriv_2 x r t).summable.hasSum.tendsto_sum_nat)
  · have hs : Summable (fun k => ‖submoduleInProof_51 x r k t‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => normLeTraceEnd x hx r hr k t)
        (summableGtTraceEnd x t)
    exact (norm_tsum_le_tsum_norm hs).trans
      (Summable.tsum_le_tsum (fun k => normLeTraceEnd x hx r hr k t) hs (summableGtTraceEnd x t))

theorem integrableGtLogDeriv (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Integrable (fun t : ℝ => logDeriv Gammaℝ (2 + t * I + r) * coreInProof_7 x (2 + t * I)) := by
  simp_rw [coneEqSum x r]
  exact (integrableGtSum_2 x hx r hr).sub ((integrableGtAdd x hx).const_mul _)

theorem logDerivEqSum (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    ∫ t : ℝ, logDeriv Gammaℝ (2 + t * I + r) * coreInProof_7 x (2 + t * I) =
      -(2 * Real.pi) * ∑' k : ℕ, coreInProof_7 x (-(2 * (k : ℂ) + r)) := by
  simp_rw [coneEqSum x r]
  rw [integral_sub (integrableGtSum_2 x hx r hr) ((integrableGtAdd x hx).const_mul _),
    integral_const_mul, integralEqZero_4 x hx, mul_zero, sub_zero]
  have h := hasSum_integral_of_dominated_convergence (μ := volume) (fun k t => traceEnd x k t)
    (fun k => (integrableInProof_18 x hx r k).1)
    (fun k => ae_of_all _ fun t => normLeTraceEnd x hx r hr k t)
    (ae_of_all _ fun t => summableGtTraceEnd x t) (integrableGtTraceEnd x)
    (ae_of_all _ fun t => (hasSumGtLogDeriv_2 x r t).summable.hasSum)
  simp_rw [integralEqAdd_2 x hx r] at h
  exact h.unique (((summableGtNorm_3 x hx r hr).of_norm).hasSum.mul_left _)

end IsCompactContDiffCondition
end Core
end DeductionImpl
