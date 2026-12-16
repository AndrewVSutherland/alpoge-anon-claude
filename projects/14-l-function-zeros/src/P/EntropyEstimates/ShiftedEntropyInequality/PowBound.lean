module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ShiftedEntropyInequality.SqrtPolynomial

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem subringBound_18 (ε : ℝ) (κ m : ℕ) (hε : 0 < ε) (hLe_85 : ε ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊) (hm : 1 ≤ m) :
    25 ≤ 5 * κ * (subringInProof_13 m : ℝ) * ε / 2 := by
  have hκ' : ε⁻¹ ^ 2 ≤ (κ : ℝ) := hκ ▸ Nat.le_ceil _
  have hN : (1 : ℝ) ≤ (subringInProof_13 m : ℝ) := by
    have h : 1 ≤ subringInProof_13 m := by
      unfold subringInProof_13
      exact Nat.choose_pos (by omega)
    exact_mod_cast h
  have hi0Impl : 0 < ε⁻¹ := inv_pos.mpr hε
  have h1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have hinv : 10 ≤ ε⁻¹ := by nlinarith
  have hMulEqBy_236 : 10 ≤ (κ : ℝ) * ε := by
    have h2 : ε⁻¹ ^ 2 * ε = ε⁻¹ := by
      rw [pow_two, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]
    have h3 : ε⁻¹ ^ 2 * ε ≤ (κ : ℝ) * ε := mul_le_mul_of_nonneg_right hκ' hε.le
    linarith
  have h4 : 10 * 1 ≤ ((κ : ℝ) * ε) * (subringInProof_13 m : ℝ) :=
    mul_le_mul hMulEqBy_236 hN (by norm_num) (by linarith)
  have h5 : 5 * (κ : ℝ) * (subringInProof_13 m : ℝ) * ε / 2 = 5 / 2 * (((κ : ℝ) * ε) * (subringInProof_13 m : ℝ)) := by ring
  rw [h5]
  linarith

theorem powBoundInProof_253 (a b : ℕ) : ∃ c : ℕ, ∀ (sc : UltrafilterTendstoAtTopRepData) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ResidueFamilyEstimates.oneInProof sc 5 * (1 + Θ ^ a + 2 * Θ ^ b) ≤ 1 := by
  refine ⟨243 * (a + b + 2), fun sc Θ hΘ hT => ?_⟩
  have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hX : 1 + Θ ^ a + 2 * Θ ^ b ≤ Θ ^ (a + b + 2) := by
    have ha : Θ ^ a ≤ Θ ^ (a + b) := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
    have hb : Θ ^ b ≤ Θ ^ (a + b) := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
    have h1 : 1 ≤ Θ ^ (a + b) := one_le_pow₀ hOneStrictBound_2
    have hsq : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith
    have h2 : Θ ^ (a + b + 2) = Θ ^ (a + b) * Θ ^ 2 := pow_add _ _ _
    have h3 : Θ ^ (a + b) * 4 ≤ Θ ^ (a + b) * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by linarith)
    linarith
  have oneLeExpExp : Θ ^ (a + b + 2) ≤ sc.T ^ ((1 : ℝ) / 243) := by
    have h : Θ ^ (a + b + 2) = (Θ ^ (243 * (a + b + 2))) ^ ((1 : ℝ) / 243) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4.le]
      congr 1
      push_cast
      ring
    rw [h]
    exact Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have hpos : 0 < sc.T ^ ((1 : ℝ) / 243) := Real.rpow_pos_of_pos hT0Impl _
  have hErrBound : ResidueFamilyEstimates.oneInProof sc 5 = (sc.T ^ ((1 : ℝ) / 243))⁻¹ := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [show ((1 : ℝ) / 3) ^ 5 = 1 / 243 by norm_num, Real.rpow_neg hT0Impl.le]
  rw [hErrBound, inv_mul_le_iff₀ hpos, mul_one]
  linarith

end ArtinLSeries.Filter
