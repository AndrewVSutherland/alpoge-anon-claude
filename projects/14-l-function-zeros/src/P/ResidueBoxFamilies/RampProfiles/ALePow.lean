module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeRpowNatCastTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.Filter ArtinLSeries.CoefficientNets

open Classical

theorem aLePow_9 (FinrankConditionHomogeneousCondition TorsionValuationSubringCondition : ℕ) (C₁ : ℝ) : ∃ C₀ : ℝ, ∃ c₀ : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ c : ℕ, c₀ ≤ c →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (Θ : ℝ) (r : ℕ) (ε₁ o M a : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T → 1 ≤ r → 0 < ε₁ → 0 ≤ o → 0 ≤ M →
    0 ≤ a → a ≤ 1 →
    a * ((FinrankConditionHomogeneousCondition : ℝ) * ((TorsionValuationSubringCondition : ℝ) * (r : ℝ) ^ 3 * √ε₁ + ResidueFamilyEstimates.oneInProof sc 5 + 0 + (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) +
        ResidueFamilyEstimates.oneInProof sc 7) * √M) + 2 * 0 ≤ (C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + ResidueFamilyEstimates.oneInProof sc 9) * √M := by
  refine ⟨(FinrankConditionHomogeneousCondition : ℝ) * TorsionValuationSubringCondition + (FinrankConditionHomogeneousCondition : ℝ) * |C₁|, (3 * FinrankConditionHomogeneousCondition + 1) ^ 19683, ?_⟩
  intro C hC c hc sc Θ r ε₁ o M a hΘ hT hr hε ho hM ha0 ha1Impl
  have hCastNonnegIdentity_22 : (0 : ℝ) ≤ FinrankConditionHomogeneousCondition := Nat.cast_nonneg _
  have evalEvalInProof_14 : (0 : ℝ) ≤ TorsionValuationSubringCondition := Nat.cast_nonneg _
  have hC0Impl : 0 ≤ C := le_trans (by positivity) hC
  have hcTImpl : (((3 * FinrankConditionHomogeneousCondition + 1) ^ 19683 : ℕ) : ℝ) ≤ sc.T := by
    have h1 : (3 * FinrankConditionHomogeneousCondition + 1) ^ 19683 ≤ c := hc
    have h2 : c < 100 ^ c := by
      first
        | exact Nat.lt_pow_self (by norm_num)
        | exact Nat.lt_pow_self (by norm_num) c
    have h3 : (100 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
    calc (((3 * FinrankConditionHomogeneousCondition + 1) ^ 19683 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast h1
      _ ≤ ((100 ^ c : ℕ) : ℝ) := by exact_mod_cast h2.le
      _ = (100 : ℝ) ^ c := by norm_cast
      _ ≤ Θ ^ c := h3
      _ ≤ sc.T := hT
  have coefficientNormInProof : 1 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < sc.T := by linarith
  have hErrBound : ∀ k : ℕ, ResidueFamilyEstimates.oneInProof sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := fun k => rfl
  have hmono : ∀ x y : ℝ, x ≤ y → sc.T ^ x ≤ sc.T ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof h
  have e5 : ResidueFamilyEstimates.oneInProof sc 5 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [hErrBound]; exact hmono _ _ (by norm_num)
  have e7Impl : ResidueFamilyEstimates.oneInProof sc 7 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [hErrBound]; exact hmono _ _ (by norm_num)
  have hPowEqHmono_6 : sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2187 : ℝ)) := hmono _ _ (by norm_num)
  have hs0 : 0 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  have hy0 : 0 ≤ sc.T ^ ((8 : ℝ) / 19683) := Real.rpow_nonneg hT0Impl.le _
  have hy : (3 * (FinrankConditionHomogeneousCondition : ℝ) + 1) ≤ sc.T ^ ((8 : ℝ) / 19683) := by
    have hpowImpl : (sc.T ^ ((8 : ℝ) / 19683)) ^ (19683 : ℕ) = sc.T ^ (8 : ℕ) := by
      rw [← Real.rpow_mul_natCast hT0Impl.le,
        show (8 : ℝ) / 19683 * ((19683 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle : (3 * (FinrankConditionHomogeneousCondition : ℝ) + 1) ^ (19683 : ℕ) ≤ (sc.T ^ ((8 : ℝ) / 19683)) ^ (19683 : ℕ) := by
      rw [hpowImpl]
      calc (3 * (FinrankConditionHomogeneousCondition : ℝ) + 1) ^ (19683 : ℕ) = (((3 * FinrankConditionHomogeneousCondition + 1) ^ 19683 : ℕ) : ℝ) := by norm_cast
        _ ≤ sc.T := hcTImpl
        _ ≤ sc.T ^ (8 : ℕ) := le_self_pow₀ coefficientNormInProof (by norm_num)
    exact (pow_le_pow_iff_left₀ (by positivity) hy0 (by norm_num)).1 hle
  have hExpEqBy_11 : ResidueFamilyEstimates.oneInProof sc 9 = sc.T ^ ((8 : ℝ) / 19683) * sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [hErrBound, ← Real.rpow_add hT0Impl]
    congr 1
    norm_num
  have hE : (FinrankConditionHomogeneousCondition : ℝ) * (ResidueFamilyEstimates.oneInProof sc 5 + sc.T ^ (-(9 / 10 : ℝ)) + ResidueFamilyEstimates.oneInProof sc 7) ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    calc (FinrankConditionHomogeneousCondition : ℝ) * (ResidueFamilyEstimates.oneInProof sc 5 + sc.T ^ (-(9 / 10 : ℝ)) + ResidueFamilyEstimates.oneInProof sc 7)
        ≤ (FinrankConditionHomogeneousCondition : ℝ) * (3 * sc.T ^ (-(1 / 2187 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hCastNonnegIdentity_22
      _ ≤ (3 * (FinrankConditionHomogeneousCondition : ℝ) + 1) * sc.T ^ (-(1 / 2187 : ℝ)) := by nlinarith
      _ ≤ sc.T ^ ((8 : ℝ) / 19683) * sc.T ^ (-(1 / 2187 : ℝ)) :=
          mul_le_mul_of_nonneg_right hy hs0
      _ = ResidueFamilyEstimates.oneInProof sc 9 := hExpEqBy_11.symm
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ (r : ℝ) ^ 3 * √ε₁ := by positivity
  have hB : (0 : ℝ) ≤ (r : ℝ) ^ 2 * o := by positivity
  have h1 : (FinrankConditionHomogeneousCondition : ℝ) * TorsionValuationSubringCondition * ((r : ℝ) ^ 3 * √ε₁) ≤ C * ((r : ℝ) ^ 3 * √ε₁) :=
    mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hC) hA
  have h2 : (FinrankConditionHomogeneousCondition : ℝ) * C₁ * ((r : ℝ) ^ 2 * o) ≤ C * ((r : ℝ) ^ 2 * o) := by
    have hc1 : (FinrankConditionHomogeneousCondition : ℝ) * C₁ ≤ C := by
      have : (FinrankConditionHomogeneousCondition : ℝ) * C₁ ≤ (FinrankConditionHomogeneousCondition : ℝ) * |C₁| := mul_le_mul_of_nonneg_left (le_abs_self _) hCastNonnegIdentity_22
      have : (0 : ℝ) ≤ (FinrankConditionHomogeneousCondition : ℝ) * TorsionValuationSubringCondition := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right hc1 hB
  have hPowEqPowLePowRightOfLeOne : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by rw [hErrBound]; exact Real.rpow_nonneg hT0Impl.le _
  have hY : (FinrankConditionHomogeneousCondition : ℝ) * ((TorsionValuationSubringCondition : ℝ) * (r : ℝ) ^ 3 * √ε₁ + ResidueFamilyEstimates.oneInProof sc 5 + 0 +
        (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + ResidueFamilyEstimates.oneInProof sc 7) ≤
      C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + ResidueFamilyEstimates.oneInProof sc 9 := by
    nlinarith [h1, h2, hE]
  have hR : 0 ≤ C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + ResidueFamilyEstimates.oneInProof sc 9 := by
    have : 0 ≤ C * ((r : ℝ) ^ 3 * √ε₁) := mul_nonneg hC0Impl hA
    have : 0 ≤ C * ((r : ℝ) ^ 2 * o) := mul_nonneg hC0Impl hB
    nlinarith
  have hOneLeSM : 0 ≤ √M := Real.sqrt_nonneg _
  have hYLeMax := mul_le_mul_of_nonneg_right hY hOneLeSM
  have primeCondition_23 : 0 ≤ (C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + ResidueFamilyEstimates.oneInProof sc 9) * √M := mul_nonneg hR hOneLeSM
  rcases le_or_gt 0 ((FinrankConditionHomogeneousCondition : ℝ) * ((TorsionValuationSubringCondition : ℝ) * (r : ℝ) ^ 3 * √ε₁ + ResidueFamilyEstimates.oneInProof sc 5 + 0 +
        (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + ResidueFamilyEstimates.oneInProof sc 7) * √M) with h | h
  · have := mul_le_of_le_one_left h ha1Impl
    linarith
  · have := mul_nonpos_of_nonneg_of_nonpos ha0 h.le
    linarith

end ArtinLSeries.RampProfiles.PowLeRpowNatCastTheory
