module
public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition
public import P.ResidueBoxFamilies.ProductApproximation.ExpToNat
public import P.ResidueBoxFamilies.RampProfiles.LogLeArtinLSeries2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.BoxShearEstimates
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

private theorem powBoundInProof_1600 {ce c : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} (hS : ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) {k₀ k₁ : ℤ} (hk : k₀ ≤ k₁)
    (hk0Impl : Real.exp (-(k₀ * η)) ≤ sc.T) (hk1Impl : Real.exp (k₁ * η) ≤ sc.T) (hK : ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T)
    (expInProof_150 : Real.exp ((k₁ - k₀) * η) ≤ sc.T) {c' : ℕ} (hc : 2 * c' + 2 ≤ c) :
    SubringOrderExponentTestData c' sc (MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr k₀ k₁) sc.T ∧
      ((MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr k₀ k₁).β * sc.T) ^ c' ≤ sc.G := by
  have coefficientNormInProof : 1 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < sc.T := by linarith
  have hKc : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    exact_mod_cast h1
  have hβ : (MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr k₀ k₁).β = h * Real.exp (k₀ * η) := rfl
  have hhT : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hS.hPowLeH
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hhT coefficientNormInProof
  have hp := Real.exp_pos (k₀ * η)
  have hExpEqBy_91 : h * Real.exp (k₀ * η) * sc.T ≤ (h * sc.T) ^ 2 := by
    have e1 : Real.exp (k₀ * η) ≤ Real.exp (k₁ * η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hη.le)
    have e2 : h * Real.exp (k₀ * η) ≤ h * sc.T := mul_le_mul_of_nonneg_left (e1.trans hk1Impl) hh.le
    calc h * Real.exp (k₀ * η) * sc.T ≤ h * sc.T * sc.T := mul_le_mul_of_nonneg_right e2 hT0Impl.le
      _ ≤ h * sc.T * (h * sc.T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hT0Impl.le hhT) (by positivity)
      _ = (h * sc.T) ^ 2 := by ring
  have hLoBound_3 : h ≤ h * Real.exp (k₀ * η) * sc.T := by
    have e1 : 1 ≤ Real.exp (k₀ * η) * sc.T := by
      rw [Real.exp_neg] at hk0Impl
      have := mul_le_mul_of_nonneg_left hk0Impl hp.le
      rwa [mul_inv_cancel₀ hp.ne'] at this
    nlinarith
  have filterInProof_54 : 0 ≤ h * Real.exp (k₀ * η) * sc.T := by positivity
  have hpowImpl : (h * Real.exp (k₀ * η) * sc.T) ^ c' ≤ (h * sc.T) ^ c := by
    calc (h * Real.exp (k₀ * η) * sc.T) ^ c' ≤ ((h * sc.T) ^ 2) ^ c' := pow_le_pow_left₀ filterInProof_54 hExpEqBy_91 c'
      _ = (h * sc.T) ^ (2 * c') := by rw [← pow_mul]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)
  have hcc : c' ≤ c := by omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hS.realInProof_7, ?_, hS.powBoundInProof_17⟩, ?_⟩
  · show (((k₁ - k₀).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKc]
    exact_mod_cast hK
  · show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKc]
    exact expInProof_150
  · rw [hβ]
    have e1 : sc.T ^ c' * sc.T ≤ h * Real.exp (k₀ * η) * sc.T := by
      calc sc.T ^ c' * sc.T = sc.T ^ (c' + 1) := by ring
        _ ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
        _ ≤ h := hS.hPowLeH
        _ ≤ _ := hLoBound_3
    exact le_of_mul_le_mul_right e1 hT0Impl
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

theorem logInProof_10 (hH : NeZeroMeasurableConditionCondition) : ∃ hScIdentity_24 : ℕ, ∀ ce : ℕ, hScIdentity_24 ≤ ce → ∃ cS : ℕ, ∀ c : ℕ, cS ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (q₀ : ℕ) (lo U : ℝ),
    ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → ResidueFamilyEstimates.TendstoNhdsCondition sc → 0 < η → η ≤ 1 / 50 → k₀ ≤ k₁ →
    q₀.Prime → (q₀ : ℝ) ≤ sc.T → Real.exp ((k₁ - k₀) * η) ≤ q₀ * (1 - 1 / sc.T) →
    Real.exp (-(k₀ * η)) ≤ sc.T → (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ → Real.exp (k₁ * η) ≤ sc.T → ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T → m ≤ sc.n →
    ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo U (m * Real.log q₀ + cS * Real.log sc.T) := by
  obtain ⟨mvPolynomialBound, hC⟩ := ArtinLSeries.MatrixDimDimData.logLeArtinLSeries hH
  refine ⟨mvPolynomialBound, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hH ce
  refine ⟨2 * (cF + mvPolynomialBound) + 2, fun c hc => ?_⟩
  intro B x w sc h η m k₀ k₁ q₀ lo U hS hByIdentity hη existsCongr hk hq₀ hMulLeMulOfNonnegLeftIdentity_3 hexpImpl hk0Impl hτ hk1Impl hK hm hlo hU
  have coefficientNormInProof : 1 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < sc.T := by linarith
  have hh : 0 < h := lt_of_lt_of_le (pow_pos hT0Impl c) hS.hPowLeH
  have hPowEqOneLePow_2 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
  have expInProof_150 : Real.exp ((k₁ - k₀) * η) ≤ sc.T := by
    have e1 : (q₀ : ℝ) * (1 - 1 / sc.T) ≤ q₀ := by
      have : 0 ≤ 1 / sc.T := by positivity
      nlinarith
    linarith
  have hKc : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    exact_mod_cast h1
  obtain ⟨hOverEqArithmetic, errInProof_15⟩ := powBoundInProof_1600 hS hh hη existsCongr hk hk0Impl hk1Impl hK expInProof_150 (c' := cF) (by omega)
  obtain ⟨hWC, conjInProof⟩ := powBoundInProof_1600 hS hh hη existsCongr hk hk0Impl hk1Impl hK expInProof_150 (c' := mvPolynomialBound) (by omega)
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hhT : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hS.hPowLeH
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hhT coefficientNormInProof
  obtain ⟨PrImpl, primeInProof_32⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
  have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := ((sc.existsComputableEffectiveCase PrImpl primeInProof_32).1).trans (sc.existsComputableEffectiveCase PrImpl primeInProof_32).2
  have hOneLeLo : (h * sc.T) ^ c ≤ sc.lo := hS.mulBoundInProof_2
  have hHahnSeriesIdentity : 1 ≤ sc.Y := ((one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe).trans hOneLeLo).trans hLtOfMulLtMulLeft
  have hY0Impl : 0 < sc.Y := by linarith
  intro P hP
  obtain ⟨hst, hle1, hdiscInProof_2, hIcoInclusion⟩ := MeasurableCeilLtSelfPowTheory.measurableConditionOfApply_2 P hP hh hη existsCongr
  have hMeasurableConditionIdentity_3 : MeasurableCondition sc.n (P.of_applyInProof h η) :=
    ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  refine ⟨fun Q _ hPosOfNeZeroIdentity mvPowerSeriesPderiv_2 => ?_, fun q _ hqz hLogLeU => ?_⟩
  · have hAevalGtElim : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
    have hMulLeAlgebraicNumbers : sc.Y ^ (sc.n + 2) ≤ Q := by
      rw [← Real.exp_log (pow_pos hY0Impl _), ← Real.exp_log hAevalGtElim]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_pow]
      push_cast at hlo ⊢
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (cF + mvPolynomialBound) + 2) hLogBound_37]
    have logInProof_149 : ((MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr k₀ k₁).β * sc.T) ^ cF ≤ sc.Y ^ 2 := by
      obtain ⟨-, -, -, hHint_2, -⟩ := hOverEqArithmetic
      have e1 : ((MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr k₀ k₁).β * sc.T) ^ cF ≤ sc.lo := hHint_2
      nlinarith
    refine hF w sc _ hOverEqArithmetic errInProof_15 hS.fderivEqElim hτ (P.of_applyInProof h η) Q hMeasurableConditionIdentity_3 hdiscInProof_2 hle1 ?_ (by linarith)
    calc sc.Y ^ sc.n * ((MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr k₀ k₁).β * sc.T) ^ cF
        ≤ sc.Y ^ sc.n * sc.Y ^ 2 := mul_le_mul_of_nonneg_left logInProof_149 (by positivity)
      _ = sc.Y ^ (sc.n + 2) := by ring
      _ ≤ Q := hMulLeAlgebraicNumbers
  · have hq0Impl : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    refine hC w sc _ ⟨⟨?_, hτ⟩, hWC⟩ conjInProof q₀ hq₀ hMulLeMulOfNonnegLeftIdentity_3 0 (MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr k₀ k₁).K
      (by simp) ?_ (P.of_applyInProof h η) m hm hst hle1 hdiscInProof_2 hIcoInclusion q ?_ (by linarith)
    · rw [hS.fderivEqElim]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hce)
    · show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ _
      rw [hKc]
      exact hexpImpl
    · have hBotDistinct : (0 : ℝ) < q₀ := by linarith
      rw [← Real.exp_log (by positivity  : (0 : ℝ) < (q₀ : ℝ) ^ m * sc.T ^ mvPolynomialBound), ← Real.exp_log hq0Impl]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_mul (by positivity)   (by positivity), Real.log_pow, Real.log_pow]
      push_cast at hqz ⊢
      have : (mvPolynomialBound : ℝ) ≤ 2 * (cF + mvPolynomialBound) + 2 := by
        have : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
        linarith
      nlinarith

theorem uLeLog_2 (hH : NeZeroMeasurableConditionCondition) : ∃ hScIdentity_24 : ℕ, ∀ ce : ℕ, hScIdentity_24 ≤ ce → ∃ cS : ℕ, ∀ c : ℕ, cS ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (lo U : ℝ),
    ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → ResidueFamilyEstimates.TendstoNhdsCondition sc → 0 < η → η ≤ 1 / 50 → k₀ ≤ k₁ →
    Real.exp ((k₁ - k₀) * η) ≤ 4 →
    Real.exp (-(k₀ * η)) ≤ sc.T → (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ → Real.exp (k₁ * η) ≤ sc.T → ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T → m ≤ sc.n →
    ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo U (m * Real.log 5 + cS * Real.log sc.T) := by
  obtain ⟨hScIdentity_24, h1⟩ := logInProof_10 hH
  refine ⟨hScIdentity_24, fun ce hce => ?_⟩
  obtain ⟨cS, h2⟩ := h1 ce hce
  refine ⟨cS, fun c hc => ?_⟩
  intro B x w sc h η m k₀ k₁ lo U hS hByIdentity hη existsCongr hk hexpImpl hk0Impl hτ hk1Impl hK hm hlo hU
  have hT := sc.tEqLeSelfPowLe
  have h5 : Real.exp ((k₁ - k₀) * η) ≤ ((5 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    have e1 : 1 / sc.T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    push_cast
    nlinarith
  have := h2 c hc B x w sc h η m k₀ k₁ 5 lo U hS hByIdentity hη existsCongr hk (by norm_num)
    (by push_cast; linarith) h5 hk0Impl hτ hk1Impl hK hm hlo hU
  simpa using this

end ArtinLSeries.BoxShearEstimates
