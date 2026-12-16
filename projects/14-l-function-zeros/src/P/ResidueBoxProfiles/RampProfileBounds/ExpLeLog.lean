module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.IndicatorProfiles

theorem expLeLog : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, artinLSeriesCutOutInWeight β r < (P : ℕ) ∧ 3 * artinLSeriesCutOutInWeight_3 h ≤ ((P : ℕ) : ℝ) * 2 ∧ 2 ≤ h * Real.exp (k₀ * η) ∧
      (∀ μ : ℝ, h * Real.exp (k₀ * η) < μ → μ ≤ 3 * h → μ ∈ windowRange (P : ℕ)) ∧
      Real.exp (logInProof_13 η * η) ≤ 3 ∧ (sc.n : ℝ) * Real.log (P : ℕ) ≤ Θ ∧
      2 * ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) + 1) * Real.sqrt (leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n) ≤
        ResidueFamilyEstimates.oneInProof sc 1 * (3 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) := by
  refine ⟨10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc hN hR P hP
  have hE := hR.env
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := by linarith
  have hβ := hN.hValuePos
  have hLtOfLtOfLeIdentity_3 : 0 < h := hN.h_pos
  have hη := hN.hValuePos_2
  have hValueNonneg_67 : (20 : ℝ) ≤ Θ := by
    have h1 : (20 : ℝ) ≤ 1 / β := by
      rw [le_div_iff₀ hβ]
      linarith [hN.hLe_12]
    linarith [hR.hLe_21]
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowBound_3 : Θ ≤ sc.T := (le_self_pow₀ hOneStrictBound_2 (by norm_num : (10 : ℕ) ≠ 0)).trans hE.hPowBound_10
  have intermediateFieldInProof_131 : sc.T ^ 10 ≤ h := hE.maxBound
  have hSwapIdentity : sc.T ≤ h := (le_self_pow₀ coefficientNormInProof (by norm_num : (10 : ℕ) ≠ 0)).trans intermediateFieldInProof_131
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := by nlinarith
  have hMulEqLeSelfPow_2 : h * sc.T ≤ sc.lo := (le_self_pow₀ hMulEqOneLeMulOfOneLeOfOneLe (by norm_num : (10 : ℕ) ≠ 0)).trans hE.mulBoundInProof_2
  have hmarkedImpl : h * 100 ≤ h * sc.T := mul_le_mul_of_nonneg_left hTBound_2 hLtOfLtOfLeIdentity_3.le
  have hScInProof : sc.lo ≤ ((P : ℕ) : ℝ) := by
    have := (sc.existsComputableEffectiveCase P hP).1
    exact_mod_cast this
  have hPY : ((P : ℕ) : ℝ) ≤ sc.Y := by
    have := (sc.existsComputableEffectiveCase P hP).2
    exact_mod_cast this
  have hMulIdentity_170 : h * 100 ≤ ((P : ℕ) : ℝ) := by linarith
  have hEpos : 0 < Real.exp (k₀ * η) := Real.exp_pos _
  have hEE : Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hIndepGt_2 : 1 ≤ Real.exp (k₀ * η) * sc.T := by
    calc (1 : ℝ) = Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) := hEE.symm
      _ ≤ Real.exp (k₀ * η) * sc.T :=
        mul_le_mul_of_nonneg_left (hR.expBound_4.trans hPowBound_3) hEpos.le
  have hT2Impl : sc.T * sc.T ≤ h := by
    have := pow_le_pow_right₀ coefficientNormInProof (show 2 ≤ 10 by norm_num)
    nlinarith
  have hlowImpl : sc.T ≤ h * Real.exp (k₀ * η) := by
    calc sc.T = sc.T * 1 := (mul_one _).symm
      _ ≤ sc.T * (Real.exp (k₀ * η) * sc.T) := mul_le_mul_of_nonneg_left hIndepGt_2 hLtOfLtOfLeIdentity.le
      _ = (sc.T * sc.T) * Real.exp (k₀ * η) := by ring
      _ ≤ h * Real.exp (k₀ * η) := mul_le_mul_of_nonneg_right hT2Impl hEpos.le
  have hLogLeS : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Θ := by
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by linarith
    have := Real.log_le_log hP0 hPY
    exact (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans hE.hLogBound_7
  refine ⟨?_, ?_, by linarith, ?_, ?_, hLogLeS, ?_⟩
  · have : ((artinLSeriesCutOutInWeight β r : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by linarith [hR.realInProof_8]
    exact_mod_cast this
  · unfold artinLSeriesCutOutInWeight_3
    linarith
  · intro μ h1 h2
    rw [w.fueterPolyaConjectureStatement.1]
    exact ⟨by linarith, by linarith⟩
  · have hSupportMembership_2 : η ≤ 1 / 2000 := by linarith [hN.hLe_3, hN.hLe_12]
    have hk : ((logInProof_13 η : ℤ) : ℝ) *  η ≤ Real.log 2 + η := by
      have hc := Int.ceil_lt_add_one   (Real.log 2 / η)
      unfold logInProof_13
      calc ((⌈Real.log 2 / η⌉ : ℤ)     : ℝ) * η ≤ (Real.log 2 / η + 1) * η :=
            mul_le_mul_of_nonneg_right hc.le hη.le
        _ = Real.log 2 + η := by rw    [add_mul, div_mul_cancel₀ _ hη.ne', one_mul]
    have hexpImpl : Real.exp η ≤ 1 + 2  * η := by
      have habs := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
      rw [abs_of_pos hη] at habs
      linarith [le_abs_self (Real.exp  η - 1)]
    calc Real.exp (((logInProof_13 η : ℤ) :  ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.2 hk
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 3 := by linarith
  ·
    have hM : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T := by
      have h1 := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 100000 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at h1
      exact hR.card_le.trans h1
    have hLeTransIdentity_107 : ((artinLSeriesCutOutInWeight β r : ℕ) : ℝ) ≤ sc.T := hR.realInProof_8.trans hPowBound_3
    have hnl0 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
    have hLogIdentity_335 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := hLogLeS.trans hPowBound_3
    have hErrBound : leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n ≤ (2 * sc.T ^ 2) ^ 2 := by
      have e : leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n =
          (((artinLSeriesCutOutInWeight β r : ℕ) : ℝ) + 1) * ((artinLSeriesCutOutInWeight β r : ℕ) : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by
        unfold leTransPushNeg
        push_cast
        ring
      have h0 : (0 : ℝ) ≤ ((artinLSeriesCutOutInWeight β r : ℕ) : ℝ) := Nat.cast_nonneg _
      have hA : (((artinLSeriesCutOutInWeight β r : ℕ) : ℝ) + 1) * ((artinLSeriesCutOutInWeight β r : ℕ) : ℝ) ^ 2 ≤ (2 * sc.T) * sc.T ^ 2 := by
        have h3 : ((artinLSeriesCutOutInWeight β r : ℕ) : ℝ) + 1 ≤ 2 * sc.T := by linarith
        have h4 : ((artinLSeriesCutOutInWeight β r : ℕ) : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ h0 hLeTransIdentity_107 2
        exact mul_le_mul h3 h4 (by positivity) (by linarith)
      rw [e]
      calc _ ≤ (2 * sc.T) * sc.T ^ 2 * sc.T := mul_le_mul hA hLogIdentity_335 hnl0 (by positivity)
        _ = 2 * sc.T ^ 4 := by ring
        _ ≤ 4 * sc.T ^ 4 := by linarith [pow_pos hLtOfLtOfLeIdentity 4]
        _ = (2 * sc.T ^ 2) ^ 2 := by ring
    have hs : Real.sqrt (leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n) ≤ 2 * sc.T ^ 2 := by
      calc Real.sqrt (leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n) ≤ Real.sqrt ((2 * sc.T ^ 2) ^ 2) := Real.sqrt_le_sqrt hErrBound
        _ = 2 * sc.T ^ 2 := Real.sqrt_sq (by positivity)
    have hM1 : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have hLHS : 2 * ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) + 1) * Real.sqrt (leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n) ≤
        8 * sc.T ^ 3 := by
      calc 2 * ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) + 1) * Real.sqrt (leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n)
          ≤ 2 * (2 * sc.T) * (2 * sc.T ^ 2) :=
            mul_le_mul (by linarith) hs (Real.sqrt_nonneg _) (by linarith)
        _ = 8 * sc.T ^ 3 := by ring
    have hLogEqBy_7 : sc.T⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 1 := by
      unfold ResidueFamilyEstimates.oneInProof
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have algebraMapInProof_148 : (1 : ℝ) ≤ ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hN.hOneLeR
      unfold artinLSeriesCutOutInWeight_2
      push_cast
      linarith [(Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ _)]
    have h6Impl : (2 : ℝ) ≤ sc.T ^ 6 := by
      have := pow_le_pow_right₀ coefficientNormInProof (show 1 ≤ 6 by norm_num)
      rw [pow_one] at this
      linarith
    have hPowEqBy_417 : 2 * sc.T ^ 4 ≤ h := by
      calc 2 * sc.T ^ 4 ≤ sc.T ^ 6 * sc.T ^ 4 := mul_le_mul_of_nonneg_right h6Impl (by positivity)
        _ = sc.T ^ 10 := by ring
        _ ≤ h := intermediateFieldInProof_131
    have hmid : 8 * sc.T ^ 3 ≤ sc.T⁻¹ * (4 * h) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hLtOfLtOfLeIdentity]
      nlinarith
    have hA : 4 * h ≤ 3 * artinLSeriesCutOutInWeight_3 h * ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ) := by
      have : h * 1 ≤ h * ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ) := mul_le_mul_of_nonneg_left algebraMapInProof_148 hLtOfLtOfLeIdentity_3.le
      unfold artinLSeriesCutOutInWeight_3
      nlinarith
    have hUnfoldIdentity_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := by
      unfold ResidueFamilyEstimates.oneInProof
      exact Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
    calc _ ≤ 8 * sc.T ^ 3 := hLHS
      _ ≤ sc.T⁻¹ * (4 * h) := hmid
      _ ≤ ResidueFamilyEstimates.oneInProof sc 1 * (3 * artinLSeriesCutOutInWeight_3 h * ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ)) :=
        mul_le_mul hLogEqBy_7 hA (by linarith) hUnfoldIdentity_2

end ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory
