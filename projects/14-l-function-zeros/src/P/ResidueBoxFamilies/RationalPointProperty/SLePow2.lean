module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix
public import P.ResidueBoxFamilies.RationalPointProperty.SubringIdentityIdentity
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.RationalPointProperty.FamZMod
public import P.ResidueBoxFamilies.RationalPointProperty.MinGt
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroLeLog
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.FamilyClosenessBounds.NeZeroCard

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BaseBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter ArtinLSeries.Base

theorem sLePow_5 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N],
    InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : FamImpl w (BoxShearEstimates.Box fun _ : matrixInProof_2 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      RationalPointInProof y R' D o → distLeAdd y S Λ e →
      AlgebraMapCondition_2 sc (fun α : matrixInProof_2 κ m => (matrixInProof_230 η m α.2).of_applyInProof h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc W ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η), (∀ α, NeZeroSubmoduleZModData (ζ α)) →
        Le zMod_2 y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) e₁) →
      RationalPointInProof (FamImpl.smul 5 (famZMod_2 (1 / 5) (fun _ : matrixInProof_2 κ m => W) y)) (5 * R' + Θ ^ C) (5 * D + sc.T ^ c) (5 * o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ => ⟨5, 300, fun C c hC hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hSt W _ hWDvdN hWcImpl y R' D o U δ e₁ S Λ e hPowEqLeCeil hbalanced_3 hD0 hbalanced hONonneg_2 hValueNonneg he₁ he0
    hValueNonneg_23 hPowBound_91 hST extInProof hU2Impl hy hMod hMatrixGtOfApply hLe
  have hs := hSt.isDedekindDomainNeIsIntegral
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hSt.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hPowEqHc : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ hOneStrictBound_2 hk).trans hSt.hPowBound_11
  have hPowEqPolynomial : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ h := fun k hk => (pow_le_pow_right₀ coefficientNormInProof hk).trans hs.hPowLeH
  have hPowEqInvAnti : Θ ^ 10 ≤ sc.T := hPowEqHc 10 (by omega)
  have hLe_56 : sc.T ^ 7 ≤ h := hPowEqPolynomial 7 (by omega)
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hLe_56
  have hLtOfLtOfLeIdentity_3 : 0 < h := by linarith
  have hTBound_3 : (10000 : ℝ) ≤ Θ ^ 2 := by
    have := mul_le_mul hΘ hΘ (by norm_num) hFrameIdentity_4; linarith
  have hPowEqMulNonneg : 100 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hΘ hFrameIdentity_4; linarith
  have logInProof_164 : (10000000000 : ℝ) ≤ sc.T := by
    have a : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    have b := hPowEqHc 5 (by omega)
    norm_num at a
    linarith
  have hLogBound_37 : Real.log sc.T ≤ Θ := by
    have : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hLtOfLtOfLeIdentity (le_mul_of_one_le_left hLtOfLtOfLeIdentity.le hh1Impl)
    linarith [hSt.hLogBound_11]
  have hLogEqBy_224 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    have : h * sc.T ^ 2 = (h * sc.T) * sc.T := by ring
    rw [this, Real.log_mul (by positivity) (by positivity)]
    linarith [hSt.hLogBound_11]
  have hPowEqPowLePowRight_17 : 2 * Θ ≤ sc.T := by
    have := hPowEqHc 2 (by omega)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hW1Impl : (1 : ℝ) ≤ W := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne W)
  have hLogEqLogNonneg_10 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hLogEqLogNatCastNonneg_13 : 0 ≤ Real.log W := Real.log_nonneg hW1Impl
  have hLeTransIdentity_40 : (W : ℝ) ≤ N := by
    have a : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
    have b := mul_le_mul_of_nonneg_left a (by linarith : (0 : ℝ) ≤ W)
    linarith
  have hLogEqLeTrans_2 : Real.log W ≤ Θ := (Real.log_le_log (by linarith) hLeTransIdentity_40).trans hSt.expBound_3
  have hTSubsetIcc : sc.T ≤ W := by
    have expInProof_148 : (1 : ℝ) ≤ (16 / ε) ^ m :=
      one_le_pow₀ (by rw [le_div_iff₀ hSt.ε_pos]; linarith [hSt.cardDepLe])
    have a : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
    have b := mul_le_mul_of_nonneg_right expInProof_148 (pow_nonneg hLtOfLtOfLeIdentity.le c)
    linarith
  have hLogEqBy_285 : 1 ≤ Real.log W := by
    have he : Real.exp 1 ≤ W := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hM : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by simp [matrixInProof_2]
  have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by
    have : 0 < κ := by
      rw [hSt.hPowIdentity]
      exact Nat.ceil_pos.mpr (by have := hSt.ε_pos; positivity)
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ m := by positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.sqrt ((Fintype.card (matrixInProof_2 κ m) : ℝ) * (Real.log N + Real.log W)) :=
    ⟨_, rfl⟩
  have hPowEqMul_4 : σ ^ 2 = (Fintype.card (matrixInProof_2 κ m) : ℝ) * (Real.log N + Real.log W) := by
    rw [hσ, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]
  have algebraMapInProof_146 : 0 ≤ σ := by rw [hσ]; exact Real.sqrt_nonneg _
  have hσ1 : 1 ≤ σ := by
    have hk : (1 : ℝ) ≤ κ * (m + 1) := by
      have := mul_le_mul hOneStrictBound_3 (by linarith : (1 : ℝ) ≤ m + 1) zero_le_one (by linarith); linarith
    have hsum : (1 : ℝ) ≤ Real.log N + Real.log W := by linarith
    have : 1 ≤ σ ^ 2 := by
      rw [hPowEqMul_4, hM]
      have := mul_le_mul hk hsum zero_le_one (by linarith)
      linarith
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self algebraMapInProof_146 hlt
    linarith
  have hPowBound_104 : σ ≤ Θ ^ 2 := by
    have a1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hSt.realInProof_13 (by linarith [hSt.realInProof_9]) (by positivity) hFrameIdentity_4
    have a2 : Real.log N + Real.log W ≤ 2 * Θ := by linarith [hSt.expBound_3]
    have a3 : (κ : ℝ) * (m + 1) * (Real.log N + Real.log W) ≤ Θ * (Θ + 1) * (2 * Θ) :=
      mul_le_mul a1 a2 (by linarith) (by positivity)
    have a4Impl : 0 ≤ Θ ^ 2 * (Θ ^ 2 - 2 * Θ - 2) := mul_nonneg (by positivity) (by linarith)
    have : σ ^ 2 ≤ (Θ ^ 2) ^ 2 := by rw [hPowEqMul_4, hM]; linarith
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self (by positivity) hlt
    linarith
  have cardInProof_130 : σ ≤ sc.T := hPowBound_104.trans (hPowEqHc 2 (by omega))
  have hHH : Real.log ((∏ _α : matrixInProof_2 κ m, (N : ℝ)) * ∏ _α : matrixInProof_2 κ m, (W : ℝ)) ≤ σ ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (pow_ne_zero _ (ne_of_gt (by linarith))) (pow_ne_zero _ (ne_of_gt (by linarith))),
      Real.log_pow, Real.log_pow, hPowEqMul_4]
    exact le_of_eq (by ring)
  have hL0Impl : 0 ≤ Real.log (σ / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 coefficientNormInProof)
  have hL : Real.log (σ / sc.T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have : Real.log (σ * sc.T) ≤ Real.log (sc.T ^ 2) :=
      Real.log_le_log (mul_pos (by linarith) hLtOfLtOfLeIdentity) (by rw [sq]; exact mul_le_mul_of_nonneg_right cardInProof_130 hLtOfLtOfLeIdentity.le)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hA : 220 * σ * (1 + Real.log (σ / sc.T⁻¹)) + 10 ≤ 661 * Θ ^ 3 := by
    have h1 : σ * (1 + Real.log (σ / sc.T⁻¹)) ≤ Θ ^ 2 * (1 + 2 * Θ) :=
      mul_le_mul hPowBound_104 (by linarith) (by linarith) (by positivity)
    have t2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_right hΘ (sq_nonneg Θ); linarith
    linarith
  have ltOfLeOfNeSubAddCancel : 3306 * Θ ^ 3 ≤ Θ ^ 5 := by
    have := mul_le_mul_of_nonneg_right hTBound_3 (pow_nonneg hFrameIdentity_4 3)
    have := pow_nonneg hFrameIdentity_4 3
    linarith
  have hPowEqLeTrans : 1 ≤ Θ ^ 3 := one_le_pow₀ hOneStrictBound_2
  have hsq : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
    rw [← Real.rpow_add hLtOfLtOfLeIdentity]; norm_num
  have hs0 : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have hValueNeZero_23 : 10 ≤ sc.T ^ (1 / 2 : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hs0 hlt
    linarith
  have hss : 10 * sc.T ^ (1 / 2 : ℝ) ≤ sc.T := by
    have := mul_le_mul_of_nonneg_right hValueNeZero_23 hs0; linarith
  have hSqrtBound_4 : Θ ^ 5 ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : Θ ^ 5 * Θ ^ 5 ≤ sc.T := by linarith [hPowEqInvAnti]
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hs0 hlt
    linarith
  have hT2Impl : (100 : ℝ) ≤ sc.T ^ 2 := by
    have := mul_le_mul coefficientNormInProof hTBound_2 (by norm_num) hLtOfLtOfLeIdentity.le; linarith
  have hTT : sc.T ≤ sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_right coefficientNormInProof hLtOfLtOfLeIdentity.le; linarith
  have hPowEqBy_506 : sc.T ^ 2 ≤ h * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_right hh1Impl (sq_nonneg sc.T); linarith
  have hr : ElimBoundHRData (h * sc.T ^ 2) sc.T sc.T⁻¹ := by
    refine ⟨?_, by linarith, ?_, ?_, le_of_eq (one_div _), inv_le_one_of_one_le₀ coefficientNormInProof, ⟨sc.ω, ?_⟩⟩
    · linarith
    · linarith
    · have h6Impl : sc.T ^ 6 ≤ h := hPowEqPolynomial 6 (by omega)
      have : sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h6Impl (by positivity)
    · have hhT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
      have permInProof_12 : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hLtOfLtOfLeIdentity_3.le hh1Impl) (sq_nonneg sc.T); linarith
      calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 :=
            pow_le_pow_left₀ (by positivity) permInProof_12 140
        _ = (h * sc.T) ^ 280 := by ring
        _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hhT (by omega)
        _ ≤ sc.ω.Λ := hs.hPowBound
  have hSubalgebraEqLeTrans_5 : 0 ≤ h * sc.T := by positivity
  have a1 : h * sc.T * 10000000000 ≤ h * sc.T * sc.T := mul_le_mul_of_nonneg_left logInProof_164 hSubalgebraEqLeTrans_5
  have a2 : sc.T ^ 8 ≤ h * sc.T := by
    have := mul_le_mul_of_nonneg_right hLe_56 hLtOfLtOfLeIdentity.le; linarith
  have a3 : 100 * sc.T ^ 7 ≤ sc.T ^ 8 := by
    have := mul_le_mul_of_nonneg_right hTBound_2 (pow_nonneg hLtOfLtOfLeIdentity.le 7); linarith
  have hP : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 7 := by
    have := mul_le_mul_of_nonneg_left (hLogEqBy_224.trans hPowEqPowLePowRight_17) (pow_nonneg hLtOfLtOfLeIdentity.le 6); linarith
  have hPowEqPowLePowRight_179 : sc.T ^ 8 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hDle : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hD1 : D + 10 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hPowEqPowNonneg_15 : 0 ≤ sc.T ^ 7 := pow_nonneg hLtOfLtOfLeIdentity.le 7
  have hPowEqPowLePowOfLeOne_3 : (53 : ℝ) ≤ sc.T ^ (1 / 50 : ℝ) := by
    have b : (53 : ℝ) ^ 50 ≤ sc.T := by
      have a : (53 : ℝ) ^ 50 ≤ Θ ^ 50 := pow_le_pow_left₀ (by norm_num) (by linarith) 50
      linarith [hPowEqHc 50 (by omega)]
    calc (53 : ℝ) = ((53 : ℝ) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) b (by norm_num)
  have hPowEqBy_488 : 53 * sc.T⁻¹ ≤ sc.T ^ (-(49 / 50 : ℝ)) := by
    have hsplit : sc.T ^ (-(49 / 50 : ℝ)) = sc.T⁻¹ * sc.T ^ (1 / 50 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hLtOfLtOfLeIdentity]; norm_num
    rw [hsplit]
    have : 0 < sc.T⁻¹ := inv_pos.mpr hLtOfLtOfLeIdentity
    have := mul_le_mul_of_nonneg_left hPowEqPowLePowOfLeOne_3 this.le
    linarith
  have powLePowIffRightOfLtOne : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ coefficientNormInProof
  have hPowEqLeSelfPow_13 : Θ ^ 5 ≤ Θ ^ C := pow_le_pow_right₀ hOneStrictBound_2 hC
  have factorialInProof_189 : R' ≤ sc.T := by linarith
  have hR1 : R' + 100 * (((1 / 5 : ℝ≥0) : ℝ) + 2) * σ * (1 + Real.log (σ / sc.T⁻¹)) + 10 ≤ sc.T := by
    push_cast; linarith
  have rangeInProof_117 := rationalPointFamZMod (q := fun _ : matrixInProof_2 κ m => N) (y := y) hr (1 / 5)
    (by exact_mod_cast (by linarith : (1 / 5 : ℝ) ≤ sc.T)) (fun _ : matrixInProof_2 κ m => W) hσ1 cardInProof_130 hHH factorialInProof_189 hR1 hDle hy
  have hsmImpl := rationalPointSmul hr 5 (by exact_mod_cast (by linarith : (5 : ℝ) ≤ sc.T)) hR1 hD1 rangeInProof_117
  refine rationalPoint hsmImpl ?_ ?_ ?_
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

end ArtinLSeries.Base.BaseBoxTheory
