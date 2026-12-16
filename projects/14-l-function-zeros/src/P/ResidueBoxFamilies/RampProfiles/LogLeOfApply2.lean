module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition
public import P.ResidueBoxFamilies.ProductApproximation.ExpToNat

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.InvAntiCeilLtAddOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem logInProof_37 {σ₀ : Type} {η : ℝ} {m r : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hr : 1 ≤ r)
    (integralNormalizationInProof : ExpCondition_2 η m g) (a : σ₀) (l : ℕ) :
    (matrixInProof_103 r (g a) l).SubringLamCondition m 0 ⌈Real.log 1.47 / η⌉ := by
  have hr' : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [matrixInProof_103]
    split_ifs with h1 h2 h2
    · apply div_le_div_of_nonneg_right _ hr'.le
      exact_mod_cast (by omega)
    all_goals first | positivity | exact le_rfl | (exfalso; omega)
  · intro j k
    simp only [matrixInProof_103]
    split_ifs with h1
    · rw [div_le_one hr']
      have : (5 * r + (r - (l + j)) - (l + j + 1 - g a k) : ℕ) ≤ 10 * r := by omega
      exact_mod_cast this
    · positivity
  · intro j k hj
    have : ¬ j < g a k := by have := integralNormalizationInProof.1 a k; omega
    simp [matrixInProof_103, this]
  · intro j k hNeInProof
    have hj : j < g a k := by
      by_contra hj
      exact hNeInProof (by simp [matrixInProof_103, hj])
    obtain ⟨h1, h2⟩ := integralNormalizationInProof.2 a k (by omega)
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      linarith
    · have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      have h4 : (k : ℝ) + 1 ≤ Real.log 1.47 / η := by rw [le_div_iff₀ hη]; exact h3
      have h5 : ((k + 1 : ℤ) : ℝ) ≤ ⌈Real.log 1.47 / η⌉ := by
        push_cast
        exact le_trans h4 (Int.le_ceil _)
      have h6Impl : k + 1 ≤ ⌈Real.log 1.47 / η⌉ := by exact_mod_cast h5
      omega

theorem logLeOfApply_4 (hH : NeZeroMeasurableConditionCondition) : ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → ExpCondition_2 η m g → 0 < η → η ≤ 1 / 10000 → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ (Q₀ : ℕ) [NeZero Q₀], sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ → Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (∀ α : σ₀ × Fin (r + 1), w.AtTopMeasureCondition sc Q₀ ((matrixInProof_103 r (g α.1) α.2).of_applyInProof h η)) := by
  intro ce
  obtain ⟨cF, hF⟩ := BoxShearEstimates.MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hH ce
  refine ⟨max cF 1, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g hSet stepsInProof h1r hrm hmn integralNormalizationInProof hValueNonneg_21 hOneBound_22 _ Q₀ _ inrInProof_38 hLogEqBy_21
  have hcF : cF ≤ c := le_trans (le_max_left _ _) hc
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hSet.hPowLeH
  have listHeightLog : 0 < h := by linarith
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := by nlinarith
  have hLe_62 : η ≤ 1 / 50 := by linarith
  have hPowBound_3 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith [stepsInProof.ge]) (by omega)) stepsInProof.pow_le
  have hPowEqPowLePowRight_81 : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe hcF
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.expLeAdd]; norm_num)
    have h1 := (sc.existsComputableEffectiveCase P hP)
    have h2 : 1 ≤ sc.lo := le_trans (one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe) hSet.mulBoundInProof_2
    linarith [h1.1, h1.2]
  set k₁ : ℤ := ⌈Real.log 1.47 / η⌉ with hk₁
  set grImpl := BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat listHeightLog hValueNonneg_21 hLe_62 0 k₁ with hgr
  have hβ : grImpl.β = h := by simp [grImpl, BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat]
  have differentiableOnEqExp : Real.log 1.47 ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.47)
    linarith
  have hx0 : 0 ≤ Real.log 1.47 / η := div_nonneg (Real.log_nonneg (by norm_num)) hValueNonneg_21.le
  have hCastNonnegIdentity_21 : 0 ≤ k₁ := Int.ceil_nonneg hx0
  have hK : (grImpl.K : ℝ) = k₁ := by
    simp only [grImpl, BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat, sub_zero]
    exact_mod_cast Int.toNat_of_nonneg hCastNonnegIdentity_21
  have hLogEqCeilLtAddOne_8 : (k₁ : ℝ) < Real.log 1.47 / η + 1 := Int.ceil_lt_add_one _
  have hEqInProof_45 : grImpl.η = η := by simp [grImpl, BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat]
  have hStepIdentity_2 : SubringOrderExponentTestData cF sc grImpl sc.T := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hSet.realInProof_7, ?_, hSet.powBoundInProof_17⟩
    · rw [hK]
      have h1 : Real.log 1.47 / η ≤ 1 / 2 * η⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right differentiableOnEqExp (inv_nonneg.2 hValueNonneg_21.le)
      have h2 := stepsInProof.eta
      have h3 := stepsInProof.ge
      nlinarith
    · rw [hK, hEqInProof_45]
      have h1 : (k₁ : ℝ) * η ≤ 1 := by
        have : (k₁ : ℝ) * η < (Real.log 1.47 / η + 1) * η := mul_lt_mul_of_pos_right hLogEqCeilLtAddOne_8 hValueNonneg_21
        rw [add_mul, div_mul_cancel₀ _ hValueNonneg_21.ne'] at this
        linarith
      have h2 : Real.exp ((k₁ : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.2 h1
      have h3 := Real.exp_one_lt_d9
      linarith
    · rw [hβ]; exact le_trans (pow_le_pow_right₀ coefficientNormInProof hcF) hSet.hPowLeH
    · rw [hβ]; exact le_trans hPowEqPowLePowRight_81 hSet.mulBoundInProof_2
    · rw [hβ]; exact le_trans hPowEqPowLePowRight_81 hSet.hPowBound
    · intro P hP
      obtain ⟨h1, h2⟩ := hSet.thin P hP
      refine ⟨h1, le_trans h2 ?_⟩
      have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ :=
        inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ coefficientNormInProof hcF)
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hG : (grImpl.β * sc.T) ^ cF ≤ sc.G := by rw [hβ]; exact le_trans hPowEqPowLePowRight_81 hSet.hPowBound_5
  have hτ : grImpl.β⁻¹ ≤ sc.τ := by rw [hβ]; exact hSet.hLe_13
  have hmn' : m ≤ sc.n := by exact_mod_cast hmn
  have hMulLeAlgebraicNumbers : sc.Y ^ sc.n * (grImpl.β * sc.T) ^ cF ≤ Q₀ := by
    rw [hβ]
    refine le_trans (mul_le_mul (pow_le_pow_right₀ hHahnSeriesIdentity (by omega)) hPowEqPowLePowRight_81 (by positivity)
      (by positivity)) inrInProof_38
  have hLogBound_37 : Real.log Q₀ ≤ sc.T := by
    refine le_trans hLogEqBy_21 ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  refine ⟨fun α => Classical.choice ?_⟩
  obtain ⟨hIs, hle, hdiscInProof_2, -⟩ := BoxShearEstimates.MeasurableCeilLtSelfPowTheory.measurableConditionOfApply_2 (matrixInProof_103 r (g α.1) α.2)
    (logInProof_37 hValueNonneg_21 h1r integralNormalizationInProof α.1 α.2) listHeightLog hValueNonneg_21 hLe_62
  have hAevalIdentity_69 : MeasurableCondition sc.n ((matrixInProof_103 r (g α.1) α.2).of_applyInProof h η) :=
    ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun j hj => hIs.2.2.2 j (le_trans hmn' hj)⟩
  exact hF w sc grImpl hStepIdentity_2 hG hSet.fderivEqElim hτ _ Q₀ hAevalIdentity_69 hdiscInProof_2 hle hMulLeAlgebraicNumbers hLogBound_37

end ArtinLSeries.RampProfiles.InvAntiCeilLtAddOneTheory
