module

public import P.ResidueBoxFamilies.ProductApproximation.PowLeNames
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog
public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.HeInvRpowTheory

theorem logIdentity_30 (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
  push_cast
  exact Real.log_pow 2 k

theorem powBoundInProof_939 {T : ℝ} (hT : 0 < T) {a b n k : ℕ} (hab : a + 2 * n ≤ b)
    (hk : (k : ℝ) * Real.log T ≤ n) : ((2 ^ a : ℕ) : ℝ) * T ^ k ≤ ((2 ^ b : ℕ) : ℝ) := by
  have hl2Impl : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : T ^ k ≤ (2 : ℝ) ^ (2 * n) := by
    rw [← Real.log_le_log_iff (pow_pos hT k) (by positivity : (0 : ℝ) < 2 ^ (2 * n)), Real.log_pow,
      Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hl2Impl hn]
  push_cast
  calc (2 : ℝ) ^ a * T ^ k ≤ 2 ^ a * 2 ^ (2 * n) := by gcongr
    _ = 2 ^ (a + 2 * n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem mulBoundInProof_514 {T Θ t τ : ℝ} (hΘ : 1 ≤ Θ) (hPowBound_3 : Θ ^ 4 ≤ T) (ht0Impl : 0 ≤ t) (htT : t ≤ T)
    (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ Θ ^ 4 * (T ^ 4)⁻¹) : ZeroFreeHalfPlane.toFunToLex τ t ≤ 2 * T⁻¹ := by
  have hT : 1 ≤ T := le_trans (one_le_pow₀ hΘ) hPowBound_3
  have hT0Impl : 0 < T := by linarith
  have hTne : T ≠ 0 := hT0Impl.ne'
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have ha : 0 < T / Θ := div_pos hT0Impl hFrameIdentity_4
  have h1 : τ ≤ ((T / Θ) ^ 4)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv]
    exact hτ
  have ltTransPolynomialIdentityLt : τ ^ ((3 : ℝ) / 4) ≤ ((T / Θ) ^ 3)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (((T / Θ) ^ 4)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow inlInProof_57 h1 (by norm_num)
      _ = ((T / Θ) ^ 3)⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (T / Θ) 4, ← Real.rpow_mul ha.le,
          show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : ((T / Θ) ^ 3)⁻¹ ≤ (T ^ 2)⁻¹ := by
    rw [div_pow, inv_div, div_le_iff₀ (by positivity)]
    have e1 : (T ^ 2)⁻¹ * T ^ 3 = T := by
      field_simp
    rw [e1]
    nlinarith [pow_le_pow_right₀ hΘ (show 3 ≤ 4 by norm_num)]
  have h3 : τ * t ≤ (T ^ 2)⁻¹ := by
    calc τ * t ≤ Θ ^ 4 * (T ^ 4)⁻¹ * T := mul_le_mul hτ htT ht0Impl (by positivity)
      _ ≤ T * (T ^ 4)⁻¹ * T := by gcongr
      _ = (T ^ 2)⁻¹ := by
        field_simp
  have h4 : 3 * τ ^ ((3 : ℝ) / 4) + τ * t ≤ (2 * T⁻¹) ^ 2 := by
    have e2 : (2 * T⁻¹) ^ 2 = 4 * (T ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow]
      norm_num
    rw [e2]
    linarith
  unfold ZeroFreeHalfPlane.toFunToLex
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * t) ≤ Real.sqrt ((2 * T⁻¹) ^ 2) := Real.sqrt_le_sqrt h4
    _ = 2 * T⁻¹ := Real.sqrt_sq (by positivity)

theorem unfoldRpowLeRpowOfExponentLeLe_4 {sc : ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData} {k : ℕ} (hk : k ≤ 9) : ResidueFamilyEstimates.oneInProof sc k ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
  unfold ResidueFamilyEstimates.oneInProof
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [sc.tEqLeSelfPowLe])
  rw [neg_le_neg_iff]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.HeInvRpowTheory

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates
set_option maxHeartbeats 800000 in
theorem existsMatrixFam (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 C₀ : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ,
    ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ : ℤ} {σ : Type} [Fintype σ]
      [DecidableEq σ] [Nonempty σ] {K P' P : σ → MatrixInProof} {e ex e₂ e₃ : ℕ} {D R o ε U δ δ₁ : ℝ}
      (θ : ℝ≥0) (u : FamImpl w (Box fun _ : σ => 2 ^ e)),
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (2 * Fintype.card σ) → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ carrierInProof_13 →
    m ≤ sc.n → (∀ α, (K α).SubringLamCondition m k₀ (logInProof_13 η)) → (∀ α, (P' α).SubringLamCondition m k₀ (logInProof_13 η)) →
    (∀ α, (P α).SubringLamCondition m k₀ (logInProof_13 η)) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → (e : ℝ) * Real.log 2 ≤ carrierInProof_13 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 →
    3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 → ex + 2 * sc.n ≤ e → e₂ + 2 * sc.n ≤ e →
    e₃ + 4 * sc.n ≤ ex → e₃ + 4 * sc.n ≤ e₂ → m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e₃ * Real.log 2 →
    (∀ J : ∀ α, w.AtTopMeasureCondition sc (2 ^ e) (ofApply h η K α),
      CondSuccCondition u (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ε * Real.sqrt (Fintype.card σ))) →
    RationalPointInProof u R D o → ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η K) u (3 * sc.n * Real.log sc.Y) U δ →
    (∀ ζ : ∀ α, NeZeroFamZModCellData w sc (2 ^ e₂) (ofApply h η P' α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le zMod_2 u (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (δ₁ * Real.sqrt (Fintype.card σ))) →
    distLeAdd u (sc.T ^ (1 / 1000 : ℝ)) 2 (sc.T)⁻¹ →
    Nonempty (MatrixMvPolynomialElimPowLeData w sc h η σ θ K P e ex e₃ (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ))) (ε + η)
      (sc.T ^ (1 / 1000 : ℝ)) 22 (sc.T)⁻¹ (3 * sc.n * Real.log sc.Y) (U - Θ) (2 * δ + η) (2 * δ₁ + η)) := by
  obtain ⟨cs, hsa⟩ := existsMatrixNeZero_4
  obtain ⟨hSubringConditionPowBound, hF⟩ := powBoundInProof_55 (cs + 1000)
  obtain ⟨hLeOfMaxLeLeft_3, hLeOfMaxLeLeft_2, hsup⟩ := mLeLog_2 hH
  refine ⟨max hSubringConditionPowBound hLeOfMaxLeLeft_3, max hLeOfMaxLeLeft_2 (cs + 1000), fun ce hce => ?_⟩
  obtain ⟨cf, hcf⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨isUnitComap, hcu⟩ := hsup ce (le_of_max_le_right hce)
  refine ⟨cf + isUnitComap + (cs + 1000), ?_⟩
  intro B x carrierInProof_13 Θ w sc h η m k₀ σ _ _ _ K P' P e ex e₂ e₃ D R o ε U δ δ₁ θ u hx hst hk₀ hX hm hK hP' hP
    hOneLeExp hIsNonarchimedeanBound hKP hHP_8 extInProof hU2Impl hR0Impl hR hD0 hD hONonneg_2 ho he hValueNonneg hδ hValueNonneg_65 hδ₁ hε0 hε hlo hex he₂ sqrtInProof_65 sqrtInProof_63 hzcImpl
    valuationAlgebraMap_5 logHeightLeNum hAlgebraMapIffValuation hupImpl hmodImpl
  obtain ⟨hByIdentity, heImpl, -, -, -, -, hCardLeR, hPowEqPowLePowRightOfLeOne, hHe_5, intermediateFieldInProof_131⟩ :=
    hcf hx (MetricSpaceCountablePolynomialDep.mono hx (by omega) (le_max_right _ _) le_rfl hst)
  have hMonoIdentity_11 := MetricSpaceCountablePolynomialDep.mono (c' := isUnitComap) (C₀' := hLeOfMaxLeLeft_2) hx (by omega) (le_max_left _ _) le_rfl hst
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLe_50 : (100 : ℝ) ≤ Θ := hst.step.ge
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans intermediateFieldInProof_131
  have listHeightLog : (0 : ℝ) < h := by linarith
  have hL0Impl : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hlh : ((cs + 1000 : ℕ) : ℝ) * Real.log sc.T ≤ Real.log h := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) intermediateFieldInProof_131
  push_cast at hlh
  have logInProof_166 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul listHeightLog.ne' hT0Impl.ne'
  have hUnfoldIdentity_3 : 0 ≤ Real.log h := Real.log_nonneg hh1Impl
  have hLogEqStep : Real.log (h * sc.T) ≤ Θ := hst.step.hT
  have hcs0 : (0 : ℝ) ≤ cs := Nat.cast_nonneg cs
  have hLogIdentity_324 : Real.log h + Real.log sc.T ≤ Θ := logInProof_166 ▸ hLogEqStep
  have hLBound_3 : 1000 * Real.log sc.T ≤ Θ := by linarith [mul_nonneg hcs0 hL0Impl]
  have hltImpl : ((cs : ℝ) + 1000) * Real.log sc.T ≤ sc.n := by
    have hc := hst.hLogBound_8
    have h1 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [logInProof_166]; linarith
    have h2 : 0 ≤ Real.log (h * sc.T) := by linarith
    push_cast at hc
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cs + 1000),
      mul_nonneg (by positivity : (0 : ℝ) ≤ cf + isUnitComap) h2]
  have hMulLeU_2 : ((10 : ℕ) : ℝ) * Real.log sc.T ≤ sc.n := by push_cast; linarith [mul_nonneg hcs0 hL0Impl]
  have hLogIdentity_273 : (cs : ℝ) * Real.log sc.T ≤ sc.n := by linarith
  have hPowEqPowPos_2 : Θ ^ (cs + 1000) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hHe_5.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have htT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have ht0Impl : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
  have hPowEqPowLePowRight_156 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowEqPowPos_2
  have hPowEqPowLePowRight_212 : Θ ^ 4 ≤ sc.T := ((pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowEqPowPos_2).trans htT
  have hPowEqPowLePowLeft_32 : Θ ^ 3 ≤ sc.T := hPowEqPowLePowRight_156.trans htT
  have hTBound_3 : 100 * Θ ≤ Θ ^ 2 := by linarith [mul_le_mul_of_nonneg_right hLe_50 hFrameIdentity_4.le]
  have hPowEqLeTrans : 100 * Θ ^ 2 ≤ Θ ^ 3 := by linarith [mul_le_mul_of_nonneg_right hLe_50 (sq_nonneg Θ)]
  have hPowBound_3 : Θ ≤ sc.T := by linarith
  have hValueNonneg_21 : 0 < η := hst.step.subringMembershipIdentity
  have hLe_80 : Θ⁻¹ ≤ η := (inv_le_comm₀ hValueNonneg_21 hFrameIdentity_4).mp hst.step.eta
  have hE0 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := Real.rpow_nonneg hT0Impl.le _
  have hE : 100 * ResidueFamilyEstimates.oneInProof sc 9 ≤ η := by
    have : 100 ≤ Θ ^ (cs + 1000) := hLe_50.trans (le_self_pow₀ hOneStrictBound_2 (by omega))
    linarith [mul_le_mul_of_nonneg_right this hE0]
  have hInvPosIdentity : (0 : ℝ) ≤ (sc.T)⁻¹ := by positivity
  have hTi : 10000 * (sc.T)⁻¹ ≤ η := by
    have : 10000 * (sc.T)⁻¹ ≤ Θ⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hT0Impl, inv_mul_eq_div, le_div_iff₀ hFrameIdentity_4]
      linarith
    linarith
  have hN1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hLogBound_64 : 2 * (Fintype.card σ : ℝ) ≤ Θ := by exact_mod_cast hst.step.names
  have hLogIdentity_85 : (e : ℝ) * Real.log 2 ≤ Θ := he.trans hst.hLe_14
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogEqLogNonneg : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hOneIdentity_13 : (0 : ℝ) ≤ (e : ℝ) * Real.log 2 := by positivity
  have logInProof_151 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.step.oneLeMulOfOneLeOfOneLe
  have hNNRealIdentity_6 : (θ : ℝ) ≤ 1 := by exact_mod_cast hIsNonarchimedeanBound
  have he'' : sc.e ≤ (sc.T ^ cs)⁻¹ :=
    heImpl.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  have hAddEqValuation_2 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  obtain ⟨hLogIdentity_152, -⟩ := hcu hx hMonoIdentity_11 hk₀ hX hm hAddEqValuation_2
  have hPowEqLeTrans_20 : 2 * (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (e : ℝ) * Real.log 2 + 1 ≤ 2 * Θ := by linarith
    linarith [mul_le_mul hLogBound_64 h1 (by positivity) hFrameIdentity_4.le]
  have hAddEqValuation_5 : 3 * sc.n * Real.log sc.Y + 30 * Real.log sc.T ≤ U := by linarith
  have hLogIdentity_242 : ∀ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ (e : ℝ) * Real.log 2 + 1 := fun _ => by
    rw [HeInvRpowTheory.logIdentity_30]; linarith
  have hLogIdentity_381 : (1 : ℝ) ≤ (e : ℝ) * Real.log 2 + 1 := by linarith
  have hLogIdentity_222 : ∀ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U := fun _ => by
    rw [HeInvRpowTheory.logIdentity_30]; linarith
  have hLogIdentity_391 : ∀ _α : σ, (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ Real.log ((2 ^ e₃ : ℕ) : ℝ) :=
    fun _ => by rw [HeInvRpowTheory.logIdentity_30]; exact hzcImpl
  have hPowIdentity_669 : ∀ _α : σ, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ =>
    HeInvRpowTheory.powBoundInProof_939 hT0Impl hex hMulLeU_2
  have hPowIdentity_457 : ∀ _α : σ, ((2 ^ e₂ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ =>
    HeInvRpowTheory.powBoundInProof_939 hT0Impl he₂ hMulLeU_2
  have hAddEqAddComm_3 : ∀ _α : σ, ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ ex : ℕ) : ℝ) := fun _ =>
    HeInvRpowTheory.powBoundInProof_939 hT0Impl (by omega) hMulLeU_2
  have hAddEqAddComm_6 : ∀ _α : σ, ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e₂ : ℕ) : ℝ) := fun _ =>
    HeInvRpowTheory.powBoundInProof_939 hT0Impl (by omega) hMulLeU_2
  have hPowIdentity_593 : ∀ _α : σ, ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ cs ≤ ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) := fun _ =>
    HeInvRpowTheory.powBoundInProof_939 hT0Impl le_rfl hLogIdentity_273
  have hc0 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hT0Impl
  have hAddEqValuation_4 : ∀ _α : σ, ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := fun _ => by
    push_cast
    gcongr
    exact Nat.le_ceil _
  have hLogIdentity_295 : ∀ _α : σ, Real.log ((2 ^ e * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun _ => by
    have hc1 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
      have := Nat.ceil_lt_add_one hT0Impl.le
      linarith
    have hlc : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
      rw [← Real.log_mul (by norm_num) hT0Impl.ne']
      exact Real.log_le_log hc0 hc1
    push_cast
    rw [Real.log_mul (by positivity) (pow_pos hc0 10).ne', Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hLogIdentity_279 : ∀ _α : σ, 3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ e : ℕ) : ℝ) := fun _ => by
    rw [HeInvRpowTheory.logIdentity_30]; exact hlo
  have hLogIdentity_135 : (ex : ℝ) ≤ e := by exact_mod_cast (show ex ≤ e by omega)
  have hLogEqMulLeMulOfNonnegRight_2 : (ex : ℝ) * Real.log 2 ≤ (e : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hLogIdentity_135 hl2Impl.le
  have inlInr : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hNe : 2 * (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ Θ * Θ := mul_le_mul hLogBound_64 hLogIdentity_85 hOneIdentity_13 hFrameIdentity_4.le
  have hAddEqAddComm_2 : ∑ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [HeInvRpowTheory.logIdentity_30, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_nonneg inlInr hOneIdentity_13]
  have f32 : ∑ _α : σ, Real.log ((2 ^ ex : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [HeInvRpowTheory.logIdentity_30, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_nonneg inlInr hOneIdentity_13, mul_le_mul_of_nonneg_left hLogEqMulLeMulOfNonnegRight_2 inlInr]
  have hLogEqBy_276 : Real.log ((∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) * ∏ _α : σ, ((2 ^ ex : ℕ) : ℝ)) ≤ Θ ^ 2 := by
    simp only [Finset.prod_const, Finset.card_univ]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, HeInvRpowTheory.logIdentity_30,
      HeInvRpowTheory.logIdentity_30]
    linarith [mul_le_mul_of_nonneg_left hLogEqMulLeMulOfNonnegRight_2 inlInr]
  have hrange : R + 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹)) + 20 ≤ Θ ^ 3 := by
    have hlg : Real.log (Θ / (sc.T)⁻¹) = Real.log Θ + Real.log sc.T := by
      rw [div_inv_eq_mul, Real.log_mul hFrameIdentity_4.ne' hT0Impl.ne']
    have hLogEqLogLeLog_5 : Real.log Θ ≤ Real.log sc.T := Real.log_le_log hFrameIdentity_4 hPowBound_3
    have hLogEqLogNonneg_63 : 0 ≤ Real.log Θ := Real.log_nonneg hOneStrictBound_2
    have hValuePos_26 : (0 : ℝ) ≤ θ := θ.2
    have hA : ((θ : ℝ) + 2) * (1 + Real.log (Θ / (sc.T)⁻¹)) ≤ 3 * (1 + Θ / 500) := by
      rw [hlg]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have hB : 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹)) ≤ 200 * Θ * (3 * (1 + Θ / 500)) := by
      calc 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹))
          = 200 * Θ * (((θ : ℝ) + 2) * (1 + Real.log (Θ / (sc.T)⁻¹))) := by ring
        _ ≤ 200 * Θ * (3 * (1 + Θ / 500)) := mul_le_mul_of_nonneg_left hA (by positivity)
    linarith
  have hPowEqBy_564 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have subgroupInProof_18 : (10 : ℝ) ^ 6 ≤ sc.T := by linarith
    have hExpBound_12 : 10 ^ 4 * Θ ≤ sc.T := by linarith
    have hT2Impl : 10 ^ 9 * Θ ≤ sc.T ^ 2 := by linarith [mul_le_mul subgroupInProof_18 hExpBound_12 (by positivity) hT0Impl.le]
    linarith [mul_le_mul_of_nonneg_left hT2Impl listHeightLog.le]
  have hp2 : ∀ k : ℕ, NeZero (2 ^ k) := fun k => ⟨by positivity⟩
  have hAevalGtElim : NeZero (2 ^ e * ⌈sc.T⌉₊ ^ 10) :=
    ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by positivity) (pow_pos (Nat.ceil_pos.mpr hT0Impl) _))⟩
  obtain ⟨st, hy, hLeadDistinct, hLogBound_50⟩ := hsa (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀)
    (lo := 3 * sc.n * Real.log sc.Y) (U := U) (zc := (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n)
    (z := (e : ℝ) * Real.log 2 + 1) (σ := σ) (K := K) (P' := P') (P := P)
    (q := fun _ => 2 ^ e) (qx := fun _ => 2 ^ ex) (q₁ := fun _ => 2 ^ e₂) (q₁' := fun _ => 2 ^ (e₃ + 2 * sc.n))
    (q₃ := fun _ => 2 ^ e₃) (Q := fun _ => 2 ^ e * ⌈sc.T⌉₊ ^ 10) (R := R) (D := D) (o := o) (ε := ε) (δ := δ)
    (δ₁ := δ₁) (S := sc.T ^ (1 / 1000 : ℝ)) (Λ := 2) (e₀ := (sc.T)⁻¹) (SubmoduleSystemMatrixCondition := h * sc.T ^ 2) (S₁ := sc.T)
    (realInProof_39 := (sc.T)⁻¹) (s := Θ) θ u hByIdentity he'' hLogIdentity_152 hK hP' hP hOneLeExp hIsNonarchimedeanBound hKP hHP_8 hPowEqLeTrans_20 hAddEqValuation_2 hAddEqValuation_5 hLogIdentity_242 hLogIdentity_381 hLogIdentity_222 hLogIdentity_391
    hPowIdentity_669 hPowIdentity_457 hAddEqAddComm_3 hAddEqAddComm_6 hPowIdentity_593 hAddEqValuation_4 hLogIdentity_295 valuationAlgebraMap_5 hLogIdentity_279 logHeightLeNum hAlgebraMapIffValuation hupImpl hmodImpl hAddEqAddComm_2 f32 hCardLeR hOneStrictBound_2 hPowBound_3 hLogEqBy_276 (hR.trans hPowBound_3)
    (hrange.trans hPowEqPowLePowLeft_32) hPowEqBy_564
  have isHomogeneousTotalDegree_4 : D + 20 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    have hl : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
      rw [Real.log_mul listHeightLog.ne' (by positivity), Real.log_pow]
      push_cast
      linarith
    have hAlgebraMapNeZero : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hh1Impl (one_le_pow₀ coefficientNormInProof))
    have h8Impl : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans intermediateFieldInProof_131
    have h7 : 40 * sc.T ^ 7 ≤ sc.T ^ 8 := by
      have := mul_le_mul_of_nonneg_right (show (40 : ℝ) ≤ sc.T by linarith) (pow_pos hT0Impl 7).le
      linarith [this]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 20 * sc.T ^ 6),
      mul_le_mul_of_nonneg_left hPowBound_3 (by positivity : (0 : ℝ) ≤ 40 * sc.T ^ 6)]
  have hIsOpenIdentity : o + (20 + 4 * (θ : ℝ)) * (sc.T)⁻¹ ≤ o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have h1 : sc.T ^ (-(9 / 10 : ℝ)) = sc.T ^ (1 / 10 : ℝ) * (sc.T)⁻¹ := by
      rw [show (-(9 / 10 : ℝ)) = 1 / 10 + (-1) by norm_num, Real.rpow_add hT0Impl, Real.rpow_neg_one]
    have h2 : Θ ≤ sc.T ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 1000 : ℝ) ≤ 1 / 10 by norm_num)
      linarith
    rw [h1]
    linarith [mul_le_mul_of_nonneg_right h2 hInvPosIdentity,
      mul_le_mul_of_nonneg_right (show 20 + 4 * (θ : ℝ) ≤ Θ by linarith) hInvPosIdentity]
  have hPowIdentity_72 : ε + ResidueFamilyEstimates.artinLSeries_4 sc ≤ ε + η := by
    have := HeInvRpowTheory.unfoldRpowLeRpowOfExponentLeLe_4 (sc := sc) (k := 3) (by norm_num)
    unfold ResidueFamilyEstimates.artinLSeries_4
    linarith
  obtain ⟨st', hy'⟩ := mvPolynomialInProof_2.mono isHomogeneousTotalDegree_4 hrange hIsOpenIdentity hPowIdentity_72 st
  have hr0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hr1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  refine ⟨⟨st', ?_, ?_, ?_⟩⟩
  · rw [hy', hy]
    exact FamilyOperations.comapSubmodule_4 _ (FamilyOperations.hXValueNonneg (ResidueFamilyEstimates.famZMod_14 hIsNonarchimedeanBound hmodImpl hAddEqAddComm_2 f32) (by norm_num) le_rfl)
  · intro naturalInProof_43 _ realInProof_53 hLogEqMulLeMulOfNonnegLeft J
    rw [hy']
    refine FamilyOperations.actInProof (hLeadDistinct naturalInProof_43 realInProof_53 (fun i => ⟨(hLogEqMulLeMulOfNonnegLeft i).1, (hLogEqMulLeMulOfNonnegLeft i).2.trans (by linarith)⟩) J) ?_
    rw [Fintype.card_sum]
    push_cast
    have hs : Real.sqrt ((Fintype.card σ : ℝ) + Fintype.card σ) ≤ 3 / 2 * Real.sqrt (Fintype.card σ) := by
      rw [show (3 / 2 : ℝ) * Real.sqrt (Fintype.card σ) = Real.sqrt ((3 / 2) ^ 2 * Fintype.card σ) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h4 := HeInvRpowTheory.unfoldRpowLeRpowOfExponentLeLe_4 (sc := sc) (k := 4) (by norm_num)
    have hOrderBound : 0 ≤ ResidueFamilyEstimates.oneInProof sc 4 := Real.rpow_nonneg hT0Impl.le _
    calc (δ + ResidueFamilyEstimates.oneInProof sc 4) * Real.sqrt ((Fintype.card σ : ℝ) + Fintype.card σ)
        ≤ (δ + ResidueFamilyEstimates.oneInProof sc 4) * (3 / 2 * Real.sqrt (Fintype.card σ)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ (2 * δ + η) * Real.sqrt (Fintype.card σ) := by
          linarith [mul_le_mul_of_nonneg_right
            (show 3 / 2 * δ + 3 / 2 * ResidueFamilyEstimates.oneInProof sc 4 ≤ 2 * δ + η by linarith) hr0]
  · intro sqrtInProof_25 hζ
    rw [hy']
    refine FamilyOperations.actInProof (hLogBound_50 sqrtInProof_25 hζ) ?_
    have hCardEqBy_152 : (Fintype.card σ : ℝ) ≤ Θ ^ 4 := by
      linarith [mul_le_mul_of_nonneg_right hOneStrictBound_2 (by positivity : (0 : ℝ) ≤ Θ ^ 3)]
    have hcoordEach_2 : (0 : ℝ) < sc.T ^ 4 := by positivity
    have hk1Impl : toFunToLex ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * (sc.T)⁻¹ := by
      refine HeInvRpowTheory.mulBoundInProof_514 hOneStrictBound_2 hPowEqPowLePowRight_212 ht0Impl htT (by positivity) ?_
      calc (sc.T ^ 9)⁻¹ ≤ (sc.T ^ 4)⁻¹ := inv_anti₀ hcoordEach_2 (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
        _ ≤ Θ ^ 4 * (sc.T ^ 4)⁻¹ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hOneStrictBound_2)
    have hk2Impl : toFunToLex ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * (sc.T)⁻¹ :=
      HeInvRpowTheory.mulBoundInProof_514 hOneStrictBound_2 hPowEqPowLePowRight_212 ht0Impl htT (by positivity)
        (mul_le_mul_of_nonneg_right hCardEqBy_152 (by positivity))
    have h3 := HeInvRpowTheory.unfoldRpowLeRpowOfExponentLeLe_4 (sc := sc) (k := 3) (by norm_num)
    have h2 := HeInvRpowTheory.unfoldRpowLeRpowOfExponentLeLe_4 (sc := sc) (k := 2) (by norm_num)
    have hPowBound_74 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 3 := Real.rpow_nonneg hT0Impl.le _
    linarith [mul_le_mul_of_nonneg_right h3 hr0, mul_le_mul_of_nonneg_right h2 hr0,
      mul_le_mul_of_nonneg_left hr1 hE0, mul_le_mul_of_nonneg_left hr1 hInvPosIdentity,
      mul_le_mul_of_nonneg_right (show 55 * (sc.T)⁻¹ + 8 * ResidueFamilyEstimates.oneInProof sc 9 ≤ η by linarith) hr0]

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
