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

theorem aLePow_8 {a T : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ T) :
    a ≤ T ^ ((n : ℝ)⁻¹) := by
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)

theorem powLeMax_15 (TorsionValuationSubringCondition gam_2 : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (Θ : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h η ε₁ : ℝ) (r κ realInProof_41 M : ℕ),
    PowLeNamesEtaBoxData c Θ sc h η M → M = realInProof_41 * κ * (r + 1) → 1 ≤ r → 1 ≤ realInProof_41 → 0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    κ = ⌈ε₁⁻¹ ^ 2⌉₊ → sc.T ^ c ≤ h →
    (r : ℝ) ≤ max Θ TorsionValuationSubringCondition ∧ (κ : ℝ) ≤ max Θ TorsionValuationSubringCondition ∧ ε₁⁻¹ ≤ max Θ TorsionValuationSubringCondition ∧ Real.log sc.Y ≤ max Θ TorsionValuationSubringCondition ∧ 100 ≤ max Θ TorsionValuationSubringCondition ∧
      (TorsionValuationSubringCondition : ℝ) ≤ max Θ TorsionValuationSubringCondition ∧ max Θ TorsionValuationSubringCondition ^ gam_2 ≤ sc.T ∧
      (∃ R : ℕ, 2 / 5 * h * max Θ TorsionValuationSubringCondition ^ TorsionValuationSubringCondition ≤ R ∧ (R : ℝ) ≤ 2 / 5 * h * sc.T) ∧
      (r : ℝ) ≤ sc.T ∧ (realInProof_41 : ℝ) ≤ sc.T ∧ 1 ≤ κ ∧
      2 * ((r : ℝ) + ((0 : ℝ≥0) : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ) ∧ (M : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  refine ⟨(TorsionValuationSubringCondition + 1) * (gam_2 + TorsionValuationSubringCondition + 1) + 3001, fun c hc Θ sc h η ε₁ r κ realInProof_41 M hS hM hr hAddSubgroupDistinct hε0 hSubMemPow hLe_78 hκ hh => ?_⟩
  have hΘ : (100 : ℝ) ≤ Θ := hS.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hExpBound_12 : Θ ^ c ≤ sc.T := hS.pow_le
  have hPowEqHc_2 : ∀ n : ℕ, n ≤ c → Θ ^ n ≤ sc.T := fun n hn => (pow_le_pow_right₀ hOneStrictBound_2 hn).trans hExpBound_12
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := (one_le_pow₀ hOneStrictBound_2).trans hExpBound_12
  have hPowBound_3 : Θ ≤ sc.T := by simpa using hPowEqHc_2 1 (by omega)
  have hTT : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
  have hhT : sc.T ≤ h := hTT.trans hh
  have listHeightLog : 0 ≤ h := by linarith
  have h10Impl : (10 : ℝ) ≤ ε₁⁻¹ := by
    have := one_div_le_one_div_of_le hε0 hSubMemPow
    simpa using this
  have hOneStrictBound_3 : 1 ≤ κ := by
    rw [hκ]
    exact Nat.ceil_pos.mpr (pow_pos (by linarith) 2)
  have hMulEqMulPos_15 : 0 < realInProof_41 * κ := Nat.mul_pos (by omega) (by omega)
  have hByIdentity_581 : κ ≤ M := by
    rw [hM]
    calc κ ≤ realInProof_41 * κ := Nat.le_mul_of_pos_left κ (by omega)
      _ ≤ realInProof_41 * κ * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hrM : r + 1 ≤ M := by
    rw [hM]
    exact Nat.le_mul_of_pos_left (r + 1) hMulEqMulPos_15
  have hNLeAdd : realInProof_41 ≤ M := by
    rw [hM]
    calc realInProof_41 ≤ realInProof_41 * κ := Nat.le_mul_of_pos_right realInProof_41 (by omega)
      _ ≤ realInProof_41 * κ * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hMBound_10 : (M : ℝ) ≤ Θ := hS.names
  have realInProof_61 : (r : ℝ) ≤ Θ := le_trans (by exact_mod_cast (show r ≤ M by omega)) hMBound_10
  have hLe_51 : (κ : ℝ) ≤ Θ := le_trans (by exact_mod_cast hByIdentity_581) hMBound_10
  have hNBound_8 : (realInProof_41 : ℝ) ≤ Θ := le_trans (by exact_mod_cast hNLeAdd) hMBound_10
  have hMaxEqLeMaxLeft_5 : Θ ≤ max Θ (TorsionValuationSubringCondition : ℝ) := le_max_left _ _
  have hSumEqDen : (TorsionValuationSubringCondition : ℝ) ≤ max Θ (TorsionValuationSubringCondition : ℝ) := le_max_right _ _
  have hSubmonoidEqMapZero : 0 ≤ max Θ (TorsionValuationSubringCondition : ℝ) := by linarith
  have hPowEqBy_621 : (TorsionValuationSubringCondition : ℝ) ≤ Θ ^ (TorsionValuationSubringCondition + 1) := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) (TorsionValuationSubringCondition + 1)
    rw [show (1 : ℝ) + (Θ - 1) = Θ by ring] at h1
    push_cast at h1
    have h2 : (0 : ℝ) ≤ (TorsionValuationSubringCondition : ℝ) := Nat.cast_nonneg TorsionValuationSubringCondition
    nlinarith
  have hPowEqMulNonneg : Θ ≤ Θ ^ (TorsionValuationSubringCondition + 1) := by simpa using pow_le_pow_right₀ hOneStrictBound_2 (show 1 ≤ TorsionValuationSubringCondition + 1 by omega)
  have hMaxEqMaxLe_6 : max Θ (TorsionValuationSubringCondition : ℝ) ≤ Θ ^ (TorsionValuationSubringCondition + 1) := max_le hPowEqMulNonneg hPowEqBy_621
  have hPrimeFactorsIdentity : ∀ n : ℕ, n ≤ gam_2 + TorsionValuationSubringCondition + 1 → max Θ (TorsionValuationSubringCondition : ℝ) ^ n ≤ sc.T := fun n hn => by
    calc max Θ (TorsionValuationSubringCondition : ℝ) ^ n ≤ (Θ ^ (TorsionValuationSubringCondition + 1)) ^ n := pow_le_pow_left₀ hSubmonoidEqMapZero hMaxEqMaxLe_6 n
      _ = Θ ^ ((TorsionValuationSubringCondition + 1) * n) := by rw [← pow_mul]
      _ ≤ sc.T := hPowEqHc_2 _ (le_trans (Nat.mul_le_mul_left _ hn) (by omega))
  have differentiableOnEqExp : Real.log sc.Y ≤ max Θ (TorsionValuationSubringCondition : ℝ) := by
    by_cases hY : Real.log sc.Y ≤ 0
    · linarith
    · have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hS.hNBound
      have := hS.oneLeMulOfOneLeOfOneLe
      nlinarith
  have hT2Impl : 2 * max Θ (TorsionValuationSubringCondition : ℝ) ^ TorsionValuationSubringCondition ≤ sc.T := by
    calc 2 * max Θ (TorsionValuationSubringCondition : ℝ) ^ TorsionValuationSubringCondition ≤ max Θ (TorsionValuationSubringCondition : ℝ) * max Θ (TorsionValuationSubringCondition : ℝ) ^ TorsionValuationSubringCondition := by gcongr; linarith
      _ = max Θ (TorsionValuationSubringCondition : ℝ) ^ (TorsionValuationSubringCondition + 1) := by ring
      _ ≤ sc.T := hPrimeFactorsIdentity _ (by omega)
  have hR : ∃ R : ℕ, 2 / 5 * h * max Θ (TorsionValuationSubringCondition : ℝ) ^ TorsionValuationSubringCondition ≤ R ∧ (R : ℝ) ≤ 2 / 5 * h * sc.T := by
    have hp0 : 0 ≤ 2 / 5 * h * max Θ (TorsionValuationSubringCondition : ℝ) ^ TorsionValuationSubringCondition := by
      have := pow_nonneg hSubmonoidEqMapZero TorsionValuationSubringCondition
      positivity
    refine ⟨⌈2 / 5 * h * max Θ (TorsionValuationSubringCondition : ℝ) ^ TorsionValuationSubringCondition⌉₊, Nat.le_ceil _, ?_⟩
    have hc' := Nat.ceil_lt_add_one hp0
    have e1 := mul_le_mul_of_nonneg_left (show max Θ (TorsionValuationSubringCondition : ℝ) ^ TorsionValuationSubringCondition ≤ sc.T / 2 by linarith) listHeightLog
    have e2 : 100 * 100 ≤ h * sc.T := mul_le_mul (by linarith) (by linarith) (by norm_num) listHeightLog
    nlinarith
  have hPowEqLeTrans_8 : (Θ ^ 2) ^ 100 ≤ sc.T := by rw [← pow_mul]; exact hPowEqHc_2 _ (by omega)
  have hLogEqLogLeLog_13 : (Θ ^ 3) ^ 1000 ≤ sc.T := by rw [← pow_mul]; exact hPowEqHc_2 _ (by omega)
  have hDivLeIffIdentity := aLePow_8 (by positivity) (by norm_num) hPowEqLeTrans_8
  have hPowEqLeTrans_65 := aLePow_8 (by positivity) (by norm_num) hLogEqLogLeLog_13
  push_cast at hDivLeIffIdentity hPowEqLeTrans_65
  refine ⟨realInProof_61.trans hMaxEqLeMaxLeft_5, hLe_51.trans hMaxEqLeMaxLeft_5, hLe_78.trans hMaxEqLeMaxLeft_5, differentiableOnEqExp, hΘ.trans hMaxEqLeMaxLeft_5, hSumEqDen, hPrimeFactorsIdentity gam_2 (by omega), hR,
    realInProof_61.trans hPowBound_3, hNBound_8.trans hPowBound_3, hOneStrictBound_3, ?_, ?_⟩
  · simp only [NNReal.coe_zero, add_zero]
    rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num]
    nlinarith
  · rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num]
    have hStarEqBy : 2 * Θ ≤ Θ * Θ := by nlinarith
    have hM0Impl : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    calc (M : ℝ) * (2 * Θ) ≤ Θ * (Θ * Θ) := mul_le_mul hMBound_10 hStarEqBy (by linarith) (by linarith)
      _ = Θ ^ 3 := by ring
      _ ≤ sc.T ^ (1000 : ℝ)⁻¹ := hPowEqLeTrans_65

end ArtinLSeries.RampProfiles.PowLeRpowNatCastTheory
