module
public import P.ResidueBoxProfiles.RampProfileBounds.DotProduct
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HPosEnvTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.CutOutInWeightImpl.matrixInProof_102 ArtinLSeries.IndicatorProfiles

theorem rangeIdentityBound : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S,
      (((((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ : ℝ≥0) : ℝ) * Real.sqrt (leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n) ≤ ResidueFamilyEstimates.oneInProof sc 1 := by
  refine ⟨2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc hN hR P hP
  have hPowBound_3 : Θ ^ 2 ≤ sc.T := hR.env.hPowBound_10
  have intermediateFieldInProof_131 : sc.T ^ 2 ≤ h := hR.env.maxBound
  have logInProof_151 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hR.env.hLogBound_7
  have realInProof_61 : (artinLSeriesCutOutInWeight β r : ℝ) ≤ Θ := hR.realInProof_8
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hr1 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight β r := by
    have hpos : 0 < 60 * (r : ℝ) / β := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
      have := hN.hValuePos
      positivity
    have : 1 ≤ artinLSeriesCutOutInWeight β r := Nat.one_le_iff_ne_zero.mpr (by
      unfold artinLSeriesCutOutInWeight; exact (Nat.ceil_pos.mpr hpos).ne')
    exact_mod_cast this
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := hr1.trans realInProof_61
  have hPosOfMulPosRightIdentity : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
  have hPY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have differentiableOnEqExp : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Θ := by
    have := Real.log_le_log hPosOfMulPosRightIdentity hPY
    have hn0Impl : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have hr0 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := by positivity
  have hErrBound : leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n ≤ 2 * Θ ^ 4 := by
    unfold leTransPushNeg
    have hA : (0 : ℝ) ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (artinLSeriesCutOutInWeight β r : ℝ) ^ 2 := by positivity
    have hB : ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (artinLSeriesCutOutInWeight β r : ℝ) ^ 2 ≤ (Θ + 1) * Θ ^ 2 := by
      have h1 : (artinLSeriesCutOutInWeight β r : ℝ) + 1 ≤ Θ + 1 := by linarith
      have h2 : (artinLSeriesCutOutInWeight β r : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hr0 realInProof_61 2
      exact mul_le_mul h1 h2 (by positivity) (by linarith)
    calc ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (artinLSeriesCutOutInWeight β r : ℝ) ^ 2 * (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)
        = ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (artinLSeriesCutOutInWeight β r : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by ring
      _ ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (artinLSeriesCutOutInWeight β r : ℝ) ^ 2 * Θ := mul_le_mul_of_nonneg_left differentiableOnEqExp hA
      _ ≤ (Θ + 1) * Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right hB (by linarith)
      _ ≤ 2 * Θ ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 3]
  have hNNRealEqBy : Real.sqrt (leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n) ≤ 2 * Θ ^ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 4]⟩
  have hρ : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by
    unfold artinLSeriesCutOutInWeight_2; push_cast
    have : (0 : ℝ) ≤ r := by positivity
    linarith
  have hh : 0 < h := hN.h_pos
  have hpos : 0 < artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_3; positivity
  have hcoe : (((((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ : ℝ≥0) : ℝ) = (3 * (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, rangeIdentity_4, Real.coe_toNNReal _ hpos.le]
    push_cast; ring
  have hden : 4 * h ≤ 3 * (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) := by
    unfold artinLSeriesCutOutInWeight_3; nlinarith
  rw [hcoe]
  have hT0Impl : 0 < sc.T := by linarith
  calc (3 * (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r))⁻¹ * Real.sqrt (leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n)
      ≤ (4 * h)⁻¹ * (2 * Θ ^ 2) := by
        apply mul_le_mul (inv_anti₀ (by positivity) hden) hNNRealEqBy (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (4 * sc.T ^ 2)⁻¹ * (2 * sc.T) := by
        apply mul_le_mul (inv_anti₀ (by positivity) (by linarith)) (by linarith) (by positivity)
          (by positivity)
    _ ≤ sc.T⁻¹ := by
        rw [show (4 * sc.T ^ 2)⁻¹ * (2 * sc.T) = (2 * sc.T)⁻¹ by field_simp; ring]
        exact inv_anti₀ hT0Impl (by linarith)
    _ = sc.T ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ ResidueFamilyEstimates.oneInProof sc 1 := by
        unfold ResidueFamilyEstimates.oneInProof
        apply Real.rpow_le_rpow_of_exponent_le coefficientNormInProof
        norm_num

end ArtinLSeries.CutOutInWeightImpl.HPosEnvTheory
