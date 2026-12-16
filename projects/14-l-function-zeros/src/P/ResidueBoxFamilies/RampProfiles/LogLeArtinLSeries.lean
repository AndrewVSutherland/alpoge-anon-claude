module

public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition
public import P.ResidueBoxFamilies.ProductApproximation.ExpToNat
public import P.ResidueBoxFamilies.RampProfiles.LogLeArtinLSeries2
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RampProfiles.PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FilterExpCondition

theorem artinLSeriesBound_2 {ce c : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} (hS : ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) {k₁ : ℤ} (hk : 0 ≤ k₁)
    (hk1Impl : Real.exp (k₁ * η) ≤ sc.T) (hK : (k₁ : ℝ) ≤ sc.T) {c' : ℕ} (hc : 2 * c' + 2 ≤ c) :
    SubringOrderExponentTestData c' sc (ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 k₁) sc.T ∧
      ((ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 k₁).β * sc.T) ^ c' ≤ sc.G := by
  have coefficientNormInProof : 1 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < sc.T := by linarith
  have hKc : (((k₁ - 0).toNat : ℕ) : ℝ) = (k₁ : ℝ) := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    rw [sub_zero] at h1 ⊢
    exact_mod_cast h1
  have hβ : (ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 k₁).β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have hhT : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hS.hPowLeH
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hhT coefficientNormInProof
  have hcc : c' ≤ c := by omega
  have hpowImpl : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe hcc
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hS.realInProof_7, ?_, hS.powBoundInProof_17⟩, ?_⟩
  · show (((k₁ - 0).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKc]
    exact hK
  · show Real.exp ((((k₁ - 0).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKc]
    exact hk1Impl
  · rw [hβ]
    exact (pow_le_pow_right₀ coefficientNormInProof hcc).trans hS.hPowLeH
  · rw [hβ]
    exact hpowImpl.trans hS.mulBoundInProof_2
  · rw [hβ]
    exact hpowImpl.trans hS.hPowBound
  · intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hcc)
    gcongr
  · rw [hβ]
    exact hpowImpl.trans hS.hPowBound_5

theorem logNonneg_76 {sc : UltrafilterTendstoAtTopRepData} {η : ℝ} (hη : 0 < η) (existsCongr : η ≤ 1 / 50) (hSubBound_2 : η⁻¹ ≤ sc.T - 1) :
    0 ≤ logInProof_3 η ∧ ((logInProof_3 η : ℤ) : ℝ) ≤ sc.T ∧ Real.exp ((logInProof_3 η : ℝ) * η) ≤ 5 * (1 - 1 / sc.T) ∧
      Real.exp ((logInProof_3 η : ℝ) * η) ≤ sc.T := by
  have hT := sc.tEqLeSelfPowLe
  have hl : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have hl2Impl : Real.log 1.8 < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlt := Real.log_two_lt_d9
  have hgt := Real.log_two_gt_d9
  have hc := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have hc0 : (0 : ℝ) ≤ Real.log 1.8 / η := div_nonneg hl.le hη.le
  have hw : (logInProof_3 η : ℝ) < Real.log 1.8 / η + 1 := hc
  have hw0 : 0 ≤ logInProof_3 η := by
    unfold logInProof_3
    exact Int.ceil_nonneg hc0
  have hdivImpl : Real.log 1.8 / η ≤ η⁻¹ := by
    rw [div_eq_mul_inv]
    have : Real.log 1.8 ≤ 1 := by linarith
    nlinarith [inv_pos.2 hη]
  have hprodImpl : (logInProof_3 η : ℝ) * η ≤ Real.log 1.8 + 1 / 50 := by
    have e1 : (logInProof_3 η : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right hw.le hη.le
    have e2 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have hexpImpl : Real.exp ((logInProof_3 η : ℝ) * η) ≤ 1.8 * 2 := by
    calc Real.exp ((logInProof_3 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log 2) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1.8 * 2 := by
          rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  have hinv : 1 / sc.T ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨hw0, by linarith, by linarith, by linarith⟩

theorem logLeArtinLSeries_2 (hH : NeZeroMeasurableConditionCondition) : ∃ mvPolynomialBound : ℕ, ∀ ce : ℕ, mvPolynomialBound ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) (P : MatrixInProof),
    ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → 0 < η → η ≤ 1 / 50 → η⁻¹ ≤ sc.T - 1 → m ≤ sc.n → P.SubringLamCondition m 0 (logInProof_3 η) →
    (∀ (Q : ℕ) [NeZero Q], sc.Y ^ sc.n * (h * sc.T) ^ c ≤ Q → Real.log Q ≤ sc.T →
        Nonempty (w.AtTopMeasureCondition sc Q (P.of_applyInProof h η))) ∧
      ∀ (q : ℕ) [NeZero q], (5 : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ : ArtinLSeries.NeZeroFamZModCellData w sc q (P.of_applyInProof h η), ArtinLSeries.ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
  obtain ⟨mvPolynomialBound, hC⟩ := ArtinLSeries.MatrixDimDimData.logLeArtinLSeries hH
  refine ⟨mvPolynomialBound, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hH ce
  refine ⟨2 * (cF + mvPolynomialBound) + 2, fun c hc => ?_⟩
  intro B x w sc h η m P hS hη existsCongr hSubBound_2 hm hP
  have coefficientNormInProof : 1 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < sc.T := by linarith
  have hh : 0 < h := lt_of_lt_of_le (pow_pos hT0Impl c) hS.hPowLeH
  have hhT : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hS.hPowLeH
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hhT coefficientNormInProof
  obtain ⟨hw0, hwTImpl, hPowEqLeSelfPow_20, hSubringIdentityIdentity_2⟩ := logNonneg_76 (sc := sc) hη existsCongr hSubBound_2
  obtain ⟨hOverEqArithmetic, errInProof_15⟩ := artinLSeriesBound_2 hS hh hη existsCongr hw0 hSubringIdentityIdentity_2 hwTImpl (c' := cF) (by omega)
  obtain ⟨hWC, conjInProof⟩ := artinLSeriesBound_2 hS hh hη existsCongr hw0 hSubringIdentityIdentity_2 hwTImpl (c' := mvPolynomialBound) (by omega)
  have hβ : (ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)).β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have hτ : (ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)).β⁻¹ ≤ sc.τ := by
    rw [hβ]
    exact hS.hLe_13
  obtain ⟨hst, hle1, hdiscInProof_2, hIcoInclusion⟩ := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.measurableConditionOfApply_2 P hP hh hη existsCongr
  have hMeasurableConditionIdentity_3 : MeasurableCondition sc.n (P.of_applyInProof h η) :=
    ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  refine ⟨fun Q _ hQ logInProof_156 => ?_, fun q _ hq hlq => ?_⟩
  · refine hF w sc _ hOverEqArithmetic errInProof_15 hS.fderivEqElim hτ (P.of_applyInProof h η) Q hMeasurableConditionIdentity_3 hdiscInProof_2 hle1 ?_ logInProof_156
    rw [hβ]
    refine le_trans ?_ hQ
    have : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)
    have hY : 0 ≤ sc.Y ^ sc.n := by
      have := hS.powBoundInProof_17
      obtain ⟨PrImpl, primeInProof_32⟩ :=
        Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
      have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := ((sc.existsComputableEffectiveCase PrImpl primeInProof_32).1).trans (sc.existsComputableEffectiveCase PrImpl primeInProof_32).2
      have hLoNonneg_2 : 0 ≤ sc.lo := le_trans (by positivity) hS.mulBoundInProof_2
      exact pow_nonneg (hLoNonneg_2.trans hLtOfMulLtMulLeft) _
    exact mul_le_mul_of_nonneg_left this hY
  · refine hC w sc _ ⟨⟨?_, hτ⟩, hWC⟩ conjInProof 5 Nat.prime_five (by push_cast; linarith [sc.tEqLeSelfPowLe]) 0
      (ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)).K (by simp) ?_ (P.of_applyInProof h η) m hm hst hle1 hdiscInProof_2 hIcoInclusion q
      ?_ (by linarith)
    · rw [hS.fderivEqElim]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hce)
    · show Real.exp ((((logInProof_3 η - 0).toNat : ℕ) : ℝ) * η) ≤ _
      have hKc : (((logInProof_3 η - 0).toNat : ℕ) : ℝ) = (logInProof_3 η : ℝ) := by
        have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hw0)
        rw [sub_zero] at h1 ⊢
        exact_mod_cast h1
      rw [hKc]
      push_cast
      exact hPowEqLeSelfPow_20
    · refine le_trans ?_ hq
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by omega)) (by positivity)

end ArtinLSeries.RampProfiles.PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory
