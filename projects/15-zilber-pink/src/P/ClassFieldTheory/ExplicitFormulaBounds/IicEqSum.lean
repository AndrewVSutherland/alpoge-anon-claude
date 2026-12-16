import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.CardValuationSubringCondition
import P.ClassFieldTheory.ExplicitFormulaBounds.AnalyticOrderNatAtCore
import P.ClassFieldTheory.ExplicitFormulaBounds.LogDerivEqSub2
import P.ClassFieldTheory.ExplicitFormulaBounds.IntegralEqMul2
import P.ClassFieldTheory.ExplicitFormulaBounds.LSeriesEqIic
import P.ClassFieldTheory.ExplicitFormulaBounds.LogDerivEqSum
import P.ClassFieldTheory.ExplicitFormulaBounds.LogDerivEqMul

namespace DeductionImpl
namespace Core

open Complex MeasureTheory

theorem iicEqSum (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ)
    (hF : DifferentiableExpCondition_3 F c m a b Q) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, c n * ((x : ℂ) - n) =
      (m : ℂ) * (coreInProof_7 x 1 + coreInProof_7 x 0) - (a : ℂ) * ∑' k : ℕ, coreInProof_7 x (-(2 * (k : ℂ))) -
        (b : ℂ) * ∑' k : ℕ, coreInProof_7 x (-(2 * (k : ℂ) + 1)) - sumLePow F (coreInProof_7 x) := by
  obtain ⟨hd, hgr, hz, -, hc, differentiableOnEqExp⟩ := hF
  have hG : ExpCondition_7 F := hgr
  have hreImpl : ∀ t : ℝ, (2 + (t : ℂ) * I).re = 2 := fun t => by simp
  have hLogBound_36 : ∀ t : ℝ, LSeries c (2 + t * I) =
      logLogDeriv m a b Q (2 + t * I) - logDeriv F (2 + t * I) := by
    intro t
    rw [differentiableOnEqExp _ (by rw [hreImpl t]; norm_num)]
    ring
  let pairIdentity : ℝ → ℂ := fun t => coreInProof_7 x (2 + t * I)
  let g0Impl : ℝ → ℂ := fun t => coreInProof_7 x (2 + t * I) / (2 + t * I - 0)
  let g1 : ℝ → ℂ := fun t => coreInProof_7 x (2 + t * I) / (2 + t * I - 1)
  let h0 : ℝ → ℂ := fun t => logDeriv Gammaℝ (2 + t * I + ((0 : ℕ) : ℂ)) * coreInProof_7 x (2 + t * I)
  let h1 : ℝ → ℂ := fun t => logDeriv Gammaℝ (2 + t * I + ((1 : ℕ) : ℂ)) * coreInProof_7 x (2 + t * I)
  let mvPolynomialInProof : ℝ → ℂ := fun t => logDeriv F (2 + t * I) * coreInProof_7 x (2 + t * I)
  have i1Impl : Integrable g0Impl := IsCompactContDiffCondition.integrableGtAdd_2 x hx 0 (by norm_num)
  have i2Impl : Integrable g1 := IsCompactContDiffCondition.integrableGtAdd_2 x hx 1 (by norm_num)
  have i3Impl : Integrable pairIdentity := IsCompactContDiffCondition.integrableGtAdd x hx
  have i4Impl : Integrable h0 := IsCompactContDiffCondition.integrableGtLogDeriv x hx 0 (by norm_num)
  have powBoundInProof_12 : Integrable h1 := IsCompactContDiffCondition.integrableGtLogDeriv x hx 1 le_rfl
  have powDivisibility : Integrable mvPolynomialInProof := IsCompactContDiffCondition.integrableGtLogDeriv_2 F hd hG hz x hx
  have v1 : ∫ t, g0Impl t = 2 * Real.pi * coreInProof_7 x 0 := IsCompactContDiffCondition.integralEqMul_2 x hx 0 (by norm_num)
  have v2 : ∫ t, g1 t = 2 * Real.pi * coreInProof_7 x 1 := IsCompactContDiffCondition.integralEqMul_2 x hx 1 (by norm_num)
  have v3 : ∫ t, pairIdentity t = 0 := IsCompactContDiffCondition.integralEqZero_4 x hx
  have gLePow : ∫ t, h0 t = -(2 * Real.pi) * ∑' k : ℕ, coreInProof_7 x (-(2 * (k : ℂ) + ((0 : ℕ) : ℂ))) :=
    IsCompactContDiffCondition.logDerivEqSum x hx 0 (by norm_num)
  have isDedekindDomainHeightOneSpectrum : ∫ t, h1 t = -(2 * Real.pi) * ∑' k : ℕ, coreInProof_7 x (-(2 * (k : ℂ) + ((1 : ℕ) : ℂ))) :=
    IsCompactContDiffCondition.logDerivEqSum x hx 1 le_rfl
  have v6 : ∫ t, mvPolynomialInProof t = 2 * Real.pi * sumLePow F (coreInProof_7 x) :=
    IsCompactContDiffCondition.logDerivEqMul F hd hG hz x hx
  have e : ∀ t : ℝ, LSeries c (2 + t * I) * coreInProof_7 x (2 + t * I) =
      (m : ℂ) * g0Impl t + (m : ℂ) * g1 t + ((Real.log Q : ℂ) / 2) * pairIdentity t +
        ((a : ℂ) * h0 t + (b : ℂ) * h1 t) - mvPolynomialInProof t := by
    intro t
    simp only [pairIdentity, g0Impl, g1, h0, h1, mvPolynomialInProof]
    rw [hLogBound_36 t]
    unfold logLogDeriv
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
    ring
  have hP := IsCompactContDiffCondition.lSeriesEqIic c ((a + b : ℕ) : ℝ) hc x hx
  simp_rw [e] at hP
  have j1Impl : Integrable (fun t => (m : ℂ) * g0Impl t) := i1Impl.const_mul _
  have j2Impl : Integrable (fun t => (m : ℂ) * g1 t) := i2Impl.const_mul _
  have hValuationSubringGtPowerSeries : Integrable (fun t => ((Real.log Q : ℂ) / 2) * pairIdentity t) := i3Impl.const_mul _
  have hPowerSeriesGt : Integrable (fun t => (a : ℂ) * h0 t) := i4Impl.const_mul _
  have gcdCondition_10 : Integrable (fun t => (b : ℂ) * h1 t) := powBoundInProof_12.const_mul _
  have hIntegrableIdentity_13 : Integrable (fun t => (m : ℂ) * g0Impl t + (m : ℂ) * g1 t) := j1Impl.add j2Impl
  have hIntegrableGtAdd_4 : Integrable (fun t => (m : ℂ) * g0Impl t + (m : ℂ) * g1 t +
      ((Real.log Q : ℂ) / 2) * pairIdentity t) := hIntegrableIdentity_13.add hValuationSubringGtPowerSeries
  have hIntegrableIdentity_9 : Integrable (fun t => (a : ℂ) * h0 t + (b : ℂ) * h1 t) := hPowerSeriesGt.add gcdCondition_10
  have hIntegrableGtAdd_3 : Integrable (fun t => (m : ℂ) * g0Impl t + (m : ℂ) * g1 t +
      ((Real.log Q : ℂ) / 2) * pairIdentity t + ((a : ℂ) * h0 t + (b : ℂ) * h1 t)) := hIntegrableGtAdd_4.add hIntegrableIdentity_9
  rw [integral_sub hIntegrableGtAdd_3 powDivisibility, integral_add hIntegrableGtAdd_4 hIntegrableIdentity_9, integral_add hIntegrableIdentity_13 hValuationSubringGtPowerSeries, integral_add j1Impl j2Impl,
    integral_add hPowerSeriesGt gcdCondition_10, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, v1, v2, v3, gLePow, isDedekindDomainHeightOneSpectrum, v6] at hP
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr this.ne')
  simp only [Nat.cast_zero, Nat.cast_one, add_zero] at hP
  apply mul_left_cancel₀ hpi
  rw [← hP]
  ring

end Core
end DeductionImpl
