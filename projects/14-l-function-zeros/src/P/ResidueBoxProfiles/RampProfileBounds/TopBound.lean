module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HPosRpowNegOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.CutOutInWeightImpl

theorem topBound_3 : ∃ c : ℕ, ∀ {sc : UltrafilterTendstoAtTopRepData} {h η β Θ : ℝ} {r M : ℕ} {k₀ : ℤ}, PowBoundAddBoundLamSqLeData h η β r k₀ →
    BoxShearEstimates.padicAlgCl c Θ sc h η M → (artinLSeriesCutOutInWeight β r : ℝ) ≤ Θ → 1 / β ≤ Θ →
    (3 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
    sc.T ≤ ((Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) : ℝ≥0) : ℝ) ∧
    ((Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) : ℝ≥0) : ℝ) ≤ sc.G ∧
    sc.G ^ 100 ≤ sc.ω.Λ ∧
    (((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (artinLSeriesCutOutInWeight β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
    ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 5 ∧
    2 / ((Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) : ℝ≥0) : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 5 ∧
    0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  refine ⟨3000, ?_⟩
  intro sc h η β Θ r M k₀ hN hE hLeTransIdentity_8 hβ
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have filterInProof_54 : 0 < β := hN.hValuePos
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hAddEqAddBound_4 : 1200 * (r : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) := by
    have h1 : 60 * (r : ℝ) / β ≤ (artinLSeriesCutOutInWeight β r : ℝ) := Nat.le_ceil _
    have h2 : 1200 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ filterInProof_54]; nlinarith [hN.hLe_12]
    linarith
  have hΘ : (1200 : ℝ) ≤ Θ := by linarith
  have realInProof_61 : 1200 * (r : ℝ) ≤ Θ := by linarith
  have hPowBound_3 : Θ ^ 3000 ≤ sc.T := hE.hPowBound_10
  have coefficientNormMvPolynomial : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg (by linarith) _) hPowBound_3 (by norm_num)
    have h2 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h2] at h1; exact h1
  have hPowEqLeTrans : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hsq : 1200 ≤ Θ ^ 2 := by nlinarith
  have hTBound_3 : 1200 * Θ ≤ Θ ^ 3 := by
    calc 1200 * Θ ≤ Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right hsq (by linarith)
      _ = Θ ^ 3 := by ring
  have hLeTransIdentity_52 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hPowBound_3
  have intermediateFieldInProof_131 : sc.T ≤ h := le_trans (le_self_pow₀ coefficientNormInProof (by norm_num)) hE.maxBound
  have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ) = (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r := by simp [artinLSeriesCutOutInWeight_2]
  have algebraMapInProof_148 : (1200 : ℝ) ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ) := by rw [hρ]; nlinarith
  have hMvPolynomialIdentity_46 : (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤ 2 * Θ := by rw [hρ]; nlinarith
  have hA0Impl : 0 ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r :=
    mul_nonneg (by unfold artinLSeriesCutOutInWeight_3; linarith [hN.h_pos]) (Nat.cast_nonneg _)
  have hA : ((Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) : ℝ≥0) : ℝ) = 7 / 5 * h * artinLSeriesCutOutInWeight_2 β r := by
    rw [Real.coe_toNNReal _ hA0Impl]; rfl
  have hhT : 100 ≤ h * sc.T := by nlinarith
  have hG : (h * sc.T) ^ 2 ≤ sc.G :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hE.hPowBound_5
  have hGT : sc.T ≤ sc.G := sc.maxBound
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hE.hPowBound_16
  · have hinv : (((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      exact inv_le_one_of_one_le₀ (by linarith)
    have hAddNeZero : ((2 * r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [hAddNeZero]; nlinarith
  · unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  · rw [hA]; unfold ResidueFamilyEstimates.oneInProof
    have hinv : sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have hB : 2 * sc.T ≤ 7 / 5 * h * artinLSeriesCutOutInWeight_2 β r := by nlinarith
    have hB0 : 0 < 7 / 5 * h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := by nlinarith
    rw [div_le_iff₀ hB0]
    calc (2 : ℝ) = sc.T⁻¹ * (2 * sc.T) := by field_simp
      _ ≤ sc.T⁻¹ * (7 / 5 * h * artinLSeriesCutOutInWeight_2 β r) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) * (7 / 5 * h * artinLSeriesCutOutInWeight_2 β r) := mul_le_mul_of_nonneg_right hinv hB0.le
  · unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_nonneg hT0Impl.le _

end ArtinLSeries.CutOutInWeightImpl.HPosRpowNegOneTheory
