module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict

@[expose] public section

noncomputable section

namespace ArtinLSeries.RampProfiles.LeOfPowLePowLeftSqrtTheory.SubIsomFinIsomData

def SqrtLogCondition (C₀ T h Θ Λ r M L R unpairPair o S σ ϖ : ℝ) (K : ℕ) (Q u X Y : ℝ) : Prop :=
  (Q = Θ ^ K) ∧ (u = T ^ ((1 : ℝ) / 10)) ∧
  (X = 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T)) ∧ (Y = h * T ^ 6) ∧ (1000 ≤ K) ∧
  (1 ≤ Θ) ∧ (0 < T) ∧ (1 ≤ T) ∧ (0 < r) ∧ (0 ≤ C₀) ∧ (Θ ^ 2 ≤ Q) ∧ ((10 : ℝ) ^ 6 ≤ Q) ∧ (0 < Q) ∧
  (1 ≤ Q) ∧ (100 * Θ ≤ Q) ∧ (∀ n : ℕ, n ≤ 10000 → Q ^ n ≤ T) ∧ (∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b) ∧
  (∀ (k : ℕ) (c : ℝ), c ≤ 10 ^ 6 → c * Q ^ k ≤ Q ^ (k + 1)) ∧ (Q ≤ T) ∧ (T ^ 10 ≤ h) ∧ (0 < h) ∧
  (1 ≤ h) ∧ (0 < T⁻¹) ∧ (T⁻¹ ≤ 1) ∧ (0 < ϖ) ∧ (ϖ ≤ h) ∧ (T ≤ ϖ) ∧ (1 ≤ ϖ) ∧ (0 < 1 / ϖ) ∧
  (1 / ϖ ≤ T⁻¹) ∧ (ϖ * (1 / ϖ) = 1) ∧ (0 < u) ∧ (Q ^ 1000 ≤ u) ∧ (1 ≤ u) ∧ (u ≤ T) ∧ (0 < u⁻¹) ∧
  (u * u⁻¹ = 1) ∧ (u⁻¹ ≤ 1) ∧ (T⁻¹ ≤ u⁻¹) ∧ (o ≤ u⁻¹) ∧ (T ^ (-(9 / 10 : ℝ)) = u * T⁻¹) ∧
  (∀ n : ℕ, n ≤ 1000 → Q ^ n * u⁻¹ ≤ 1) ∧ (1 ≤ Real.log T) ∧ (1 ≤ h * T) ∧ (Real.log T ≤ Θ) ∧
  (Real.log S = 3 * Real.log (h * T)) ∧ (0 ≤ Real.log S) ∧ (Real.log S ≤ 3 * Q) ∧ (0 ≤ M * L) ∧
  (M * L ≤ Θ ^ 2) ∧ (0 ≤ Real.sqrt (M * L)) ∧ (Real.sqrt (M * L) ^ 2 = M * L) ∧
  (1 ≤ Real.sqrt (M * L)) ∧ (Real.sqrt (M * L) ≤ Θ) ∧ (1 ≤ σ) ∧ (σ ≤ Q) ∧ (σ ≤ T) ∧
  (Real.log (σ / T⁻¹) = Real.log σ + Real.log T) ∧ (0 ≤ Real.log σ) ∧ (Real.log σ ≤ Real.log T) ∧
  (0 ≤ Real.log (σ / T⁻¹)) ∧ (1 + Real.log (σ / T⁻¹) ≤ Q) ∧ (1 ≤ r ^ 2) ∧ (r ≤ r ^ 2) ∧
  (0 ≤ Real.sqrt (M * L) * Real.log T) ∧ (X * ϖ ≤ unpairPair) ∧ (R ≤ Q) ∧ (C₀ ≤ Q) ∧ (0 < unpairPair) ∧
  (unpairPair ≤ Q * ϖ) ∧ (unpairPair / ϖ ≤ Q) ∧ (0 ≤ unpairPair / ϖ) ∧ (0 ≤ Real.log (6 * unpairPair)) ∧
  (Real.log (6 * unpairPair) ≤ 3 * Q) ∧ (unpairPair * Real.log (6 * unpairPair) / ϖ ≤ 3 * Q ^ 2) ∧
  (0 ≤ unpairPair * Real.log (6 * unpairPair) / ϖ) ∧ (0 ≤ Real.sqrt r) ∧ (1 ≤ Real.sqrt r) ∧ (Real.sqrt r ≤ r) ∧
  (Real.sqrt (r ^ 3) = r * Real.sqrt r) ∧ (1 ≤ r * Real.sqrt r) ∧ (r * Real.sqrt r ≤ Q ^ 2) ∧
  ((r * Real.sqrt r) ^ 2 = r ^ 3) ∧ (0 < T ^ 6) ∧ (1 ≤ T ^ 6) ∧ (0 ≤ Y) ∧ (h * T ≤ Y) ∧
  (T ^ 6 ≤ Y) ∧ (h ≤ Y) ∧ (1 ≤ Y) ∧ (S = h ^ 3 * T ^ 3) ∧ (Q ^ 11 * Y ≤ S / 10 ^ 9) ∧ (T ≤ S) ∧
  (T ^ 8 ≤ S) ∧ ((10 : ℝ) ^ 9 ≤ T) ∧ (S ^ 140 ≤ Λ)

theorem algebraMapMapRingHom (C₀ T h Θ Λ r M L R unpairPair o S σ ϖ : ℝ) (K : ℕ) (hIntermediateFieldNonneg : K = ⌈1000 * C₀⌉₊ + 1) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (hPowBound_3 : Θ ^ (10000 * K) ≤ T) (intermediateFieldInProof_131 : T ^ (10000 * K) ≤ h) (hΛ : (h * T) ^ (10000 * K) ≤ Λ)
    (hhT : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) (hMBound_10 : M ≤ Θ) (hL1Impl : 1 ≤ L) (hLBound_3 : L ≤ Θ)
    (sqrtInProof_23 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ unpairPair)
    (unpairPair_7 : unpairPair ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hR : 1 ≤ R) (hPrimrecSuccIdentity : o ≤ T ^ (-(6 / 10 : ℝ)))
    (hSd : S = (h * T) ^ 3) (hSqrtIdentity : σ = Real.sqrt (M * L) + 1) (hMulIdentity_107 : ϖ = 2 / 5 * h) :
    ∃ Q u X Y : ℝ, SqrtLogCondition C₀ T h Θ Λ r M L R unpairPair o S σ ϖ K Q u X Y := by
  have hK1 : 1000 * C₀ ≤ (K : ℝ) := by
    have := Nat.le_ceil (1000 * C₀); rw [hIntermediateFieldNonneg]; push_cast; linarith
  have hK : 1000 ≤ K := by exact_mod_cast (show (1000 : ℝ) ≤ K by linarith)
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hr0 : 0 < r := by linarith
  have hC0Impl : 0 ≤ C₀ := by linarith
  obtain ⟨Q, hNatDegreeLeN_2⟩ : ∃ Q : ℝ, Q = Θ ^ K := ⟨_, rfl⟩
  have hTBound_3 : Θ ^ 2 ≤ Q := by rw [hNatDegreeLeN_2]; exact pow_le_pow_right₀ hOneStrictBound_2 (by omega)
  have hPowEqLeTrans : Θ ^ 3 ≤ Q := by rw [hNatDegreeLeN_2]; exact pow_le_pow_right₀ hOneStrictBound_2 (by omega)
  have hmarkedImpl : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := by gcongr
  have hLogEqBy_43 : (10 : ℝ) ^ 6 ≤ Q := by norm_num at hmarkedImpl ⊢; linarith
  have hAevalGtElim : 0 < Q := by linarith
  have hQ1Impl : 1 ≤ Q := by linarith
  have hMulEqBy_53 : 100 * Θ ≤ Q := by
    linarith [hTBound_3, mul_le_mul_of_nonneg_right hΘ (by linarith : (0 : ℝ) ≤ Θ)]
  have hLogLePow_11 : Q ^ 10000 ≤ T := by rw [hNatDegreeLeN_2, ← pow_mul, Nat.mul_comm]; exact hPowBound_3
  have hQp : ∀ n : ℕ, n ≤ 10000 → Q ^ n ≤ T := fun n hn => (pow_le_pow_right₀ hQ1Impl hn).trans hLogLePow_11
  have hleInProof : ∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b := fun a b hab => pow_le_pow_right₀ hQ1Impl hab
  have hQs : ∀ (k : ℕ) (c : ℝ), c ≤ 10 ^ 6 → c * Q ^ k ≤ Q ^ (k + 1) := fun k c hc => by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left (hc.trans hLogEqBy_43) (pow_pos hAevalGtElim k).le]
  have hSqrt_5 : Q ≤ T := by simpa using hQp 1 (by norm_num)
  have hPowEqPowLePowRight_38 : T ^ 10 ≤ h := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans intermediateFieldInProof_131
  have hLeSelfPowIdentity_20 : T ≤ h := (le_self_pow₀ coefficientNormInProof (by norm_num)).trans hPowEqPowLePowRight_38
  have listHeightLog : 0 < h := by linarith
  have hh1Impl : 1 ≤ h := by linarith
  have ht0Impl : 0 < T⁻¹ := inv_pos.2 hT0Impl
  have htT : T * T⁻¹ = 1 := mul_inv_cancel₀ hT0Impl.ne'
  have ht1Impl : T⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right coefficientNormInProof ht0Impl.le]
  have hValueNeZero_16 : 0 < ϖ := by rw [hMulIdentity_107]; linarith
  have hSqrt_4 : ϖ ≤ h := by rw [hMulIdentity_107]; linarith
  have hByIdentity_8 : T ≤ ϖ := by
    rw [hMulIdentity_107]
    have : T ^ 2 ≤ T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hT hT0Impl.le]
  have hOneStrictBound_5 : 1 ≤ ϖ := by linarith
  have hOneDivPosIdentity_2 : 0 < 1 / ϖ := one_div_pos.2 hValueNeZero_16
  have hAevalEqPow : 1 / ϖ ≤ T⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le hT0Impl hByIdentity_8
  have hMulEqMulOneDivCancel : ϖ * (1 / ϖ) = 1 := mul_one_div_cancel hValueNeZero_16.ne'
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = T ^ ((1 : ℝ) / 10) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hud]; exact Real.rpow_pos_of_pos hT0Impl _
  have hCoeffIdentity_3 : u ^ 10 = T := by
    rw [hud, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hAevalEqZero_3 : Q ^ 1000 ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hu0.le ?_
    rw [hCoeffIdentity_3, ← pow_mul]; exact hQp _ (by norm_num)
  have hu1 : 1 ≤ u := (one_le_pow₀ hQ1Impl).trans hAevalEqZero_3
  have logNumberField_3 : u ≤ T := by rw [← hCoeffIdentity_3]; exact le_self_pow₀ hu1 (by norm_num)
  have hInvPosIdentity_4 : 0 < u⁻¹ := inv_pos.2 hu0
  have hIdealGtElim : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
  have hMulLeMulOfNonnegRightIdentity_27 : u⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hu1 hInvPosIdentity_4.le]
  have htu : T⁻¹ ≤ u⁻¹ := by
    have := one_div_le_one_div_of_le hu0 logNumberField_3; rwa [one_div, one_div] at this
  have onePosFinrank : o ≤ u⁻¹ := by
    refine hPrimrecSuccIdentity.trans ?_
    rw [hud, ← Real.rpow_neg hT0Impl.le]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hPowEqMul_5 : T ^ (-(9 / 10 : ℝ)) = u * T⁻¹ := by
    rw [hud, ← Real.rpow_neg_one, ← Real.rpow_add hT0Impl]; congr 1; norm_num
  have hPowIdentity_161 : ∀ n : ℕ, n ≤ 1000 → Q ^ n * u⁻¹ ≤ 1 := fun n hn => by
    rw [← hIdealGtElim]; exact mul_le_mul_of_nonneg_right ((hleInProof n 1000 hn).trans hAevalEqZero_3) hInvPosIdentity_4.le
  have hLogEqBy_64 : 1 ≤ Real.log T := by
    have h1 : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hLogBound_42 : Real.log T ≤ Θ := (Real.log_le_log hT0Impl (le_mul_of_one_le_left hT0Impl.le hh1Impl)).trans hhT
  have hlh : Real.log h ≤ Θ := (Real.log_le_log listHeightLog (le_mul_of_one_le_right listHeightLog.le coefficientNormInProof)).trans hhT
  have hLogBound_44 : Real.log S = 3 * Real.log (h * T) := by rw [hSd, Real.log_pow]; norm_num
  have hLogEqLogNonneg_27 : 0 ≤ Real.log (h * T) := Real.log_nonneg hMulEqOneLeMulOfOneLeOfOneLe
  have hLogEqLogNonneg_40 : 0 ≤ Real.log S := by rw [hLogBound_44]; linarith
  have hLogIdentity_100 : Real.log S ≤ 3 * Q := by rw [hLogBound_44]; linarith
  have hMulEqMulNonneg_25 : 0 ≤ M * L := mul_nonneg (by linarith) (by linarith)
  have extInProof_7 : 1 ≤ M * L := one_le_mul_of_one_le_of_one_le (by linarith) hL1Impl
  have hPowEqMulLeMul_6 : M * L ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul hMBound_10 hLBound_3 (by linarith) (by linarith)
  have hs0 : 0 ≤ Real.sqrt (M * L) := Real.sqrt_nonneg _
  have hs2Impl : Real.sqrt (M * L) ^ 2 = M * L := Real.sq_sqrt hMulEqMulNonneg_25
  have hs1 : 1 ≤ Real.sqrt (M * L) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt extInProof_7
  have hSupportEqMemCoe : Real.sqrt (M * L) ≤ Θ := (Real.sqrt_le_sqrt hPowEqMulLeMul_6).trans_eq (Real.sqrt_sq (by linarith))
  have hσ1 : 1 ≤ σ := by rw [hSqrtIdentity]; linarith
  have algebraMapInProof_167 : σ ≤ Q := by rw [hSqrtIdentity]; linarith
  have cardInProof_130 : σ ≤ T := by linarith
  have hlam : Real.log (σ / T⁻¹) = Real.log σ + Real.log T := by
    rw [div_inv_eq_mul, Real.log_mul (by linarith : (0 : ℝ) < σ).ne' hT0Impl.ne']
  have hLogEqLogNonneg_22 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have hLogEqLogLeLog_17 : Real.log σ ≤ Real.log T := Real.log_le_log (by linarith) cardInProof_130
  have hLamNonneg_2 : 0 ≤ Real.log (σ / T⁻¹) := by rw [hlam]; linarith
  have hLogIdentity_146 : 1 + Real.log (σ / T⁻¹) ≤ Q := by rw [hlam]; linarith
  have hr2Impl : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have hPowEqLeSelfPow_17 : r ≤ r ^ 2 := le_self_pow₀ hr (by norm_num)
  have hSideEqMulNonneg : 0 ≤ Real.sqrt (M * L) * Real.log T := mul_nonneg hs0 (by linarith)
  obtain ⟨X, hDerivativeIdentity_3⟩ : ∃ X : ℝ, X = 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) :=
    ⟨_, rfl⟩
  rw [← hDerivativeIdentity_3] at sqrtInProof_23
  obtain ⟨E, detFinThree_13⟩ : ∃ E : ℝ, E = Θ ^ (1000 * C₀) := ⟨_, rfl⟩
  rw [← detFinThree_13] at unpairPair_7
  have hGt_9 : E ≤ Q := by
    rw [detFinThree_13, hNatDegreeLeN_2, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 hK1
  have hUnpairPairIdentity_2 : X * ϖ ≤ unpairPair := by rw [hMulIdentity_107]; exact sqrtInProof_23
  have hUnpairPairIdentity_5 : unpairPair ≤ ϖ * E := by rw [hMulIdentity_107]; exact unpairPair_7
  have hXE : X ≤ E := by
    by_contra hc; push_neg at hc; have := mul_lt_mul_of_pos_right hc hValueNeZero_16; linarith
  have hA : 1000 ≤ 1000 * C₀ * r ^ 2 := by
    have := one_le_mul_of_one_le_of_one_le hC₀ hr2Impl; linarith
  have hXR : 1000 * R ≤ X := by
    rw [hDerivativeIdentity_3]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2 - 1000) (by linarith : (0 : ℝ) ≤ R),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2) hSideEqMulNonneg]
  have hXC : 1000 * C₀ ≤ X := by
    rw [hDerivativeIdentity_3]
    have h1 : 1 ≤ r ^ 2 * R := one_le_mul_of_one_le_of_one_le hr2Impl hR
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1000 * C₀),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2) hSideEqMulNonneg]
  have extInProof_16 : R ≤ Q := by linarith
  have hSqrt_6 : C₀ ≤ Q := by linarith
  have hMulEqMulLeMulOfNonnegRight_30 : 1000 * ϖ ≤ X * ϖ := mul_le_mul_of_nonneg_right (by linarith) hValueNeZero_16.le
  have hCastNonnegIdentity_12 : 0 < unpairPair := by linarith
  have hUnpairPairEqMulLeMulOfNonnegLeft : unpairPair ≤ Q * ϖ := by linarith [mul_le_mul_of_nonneg_left hGt_9 hValueNeZero_16.le]
  have hUnpairPairEqDivLeIff : unpairPair / ϖ ≤ Q := (div_le_iff₀ hValueNeZero_16).2 hUnpairPairEqMulLeMulOfNonnegLeft
  have hUnpairPairEqDivNonneg : 0 ≤ unpairPair / ϖ := div_nonneg hCastNonnegIdentity_12.le hValueNeZero_16.le
  have hLogEqLogNonneg_11 : 0 ≤ Real.log (6 * unpairPair) := Real.log_nonneg (by linarith)
  have hLogEqBy_86 : Real.log (6 * unpairPair) ≤ 3 * Q := by
    have h1 : 6 * unpairPair ≤ h * Q ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hSqrt_4 hAevalGtElim.le,
        mul_nonneg (mul_nonneg listHeightLog.le hAevalGtElim.le) (by linarith : (0 : ℝ) ≤ Q - 6)]
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_mul listHeightLog.ne' (pow_pos hAevalGtElim 2).ne', Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos hAevalGtElim
    push_cast at h2
    linarith
  have hUnpairPairEqBy : unpairPair * Real.log (6 * unpairPair) / ϖ ≤ 3 * Q ^ 2 := by
    have a1 : unpairPair * Real.log (6 * unpairPair) / ϖ = unpairPair / ϖ * Real.log (6 * unpairPair) := by ring
    have a2 : unpairPair / ϖ * Real.log (6 * unpairPair) ≤ Q * (3 * Q) := mul_le_mul hUnpairPairEqDivLeIff hLogEqBy_86 hLogEqLogNonneg_11 hAevalGtElim.le
    linarith
  have hUnpairPairEqDivNonneg_2 : 0 ≤ unpairPair * Real.log (6 * unpairPair) / ϖ := div_nonneg (mul_nonneg hCastNonnegIdentity_12.le hLogEqLogNonneg_11) hValueNeZero_16.le
  have hSqrtEqSqrtNonneg_4 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hSqrtEqSqSqrt : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
  have hSqrtEqBy_13 : 1 ≤ Real.sqrt r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hr
  have hSqrtEqSqrtLeSqrt_4 : Real.sqrt r ≤ r := (Real.sqrt_le_sqrt hPowEqLeSelfPow_17).trans_eq (Real.sqrt_sq hr0.le)
  have hr3Impl : Real.sqrt (r ^ 3) = r * Real.sqrt r := by
    rw [show r ^ 3 = r ^ 2 * r by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le]
  have hSqrtEqOneLeMulOfOneLeOfOneLe : 1 ≤ r * Real.sqrt r := one_le_mul_of_one_le_of_one_le hr hSqrtEqBy_13
  have hSqrtEqBy_8 : r * Real.sqrt r ≤ Q ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) hSqrtEqSqrtNonneg_4 hAevalGtElim.le
  have hSqrtEqMulPow : (r * Real.sqrt r) ^ 2 = r ^ 3 := by rw [mul_pow, hSqrtEqSqSqrt]; ring
  obtain ⟨Y, differentiableOnBall_3⟩ : ∃ Y : ℝ, Y = h * T ^ 6 := ⟨_, rfl⟩
  have subgroupInProof_18 : 0 < T ^ 6 := pow_pos hT0Impl 6
  have hPowEqLeSelfPow_9 : 1 ≤ T ^ 6 := one_le_pow₀ coefficientNormInProof
  have hY0Impl : 0 ≤ Y := by rw [differentiableOnBall_3]; exact (mul_pos listHeightLog subgroupInProof_18).le
  have hMulEqBy_55 : h * T ≤ Y := by
    rw [differentiableOnBall_3]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ coefficientNormInProof (by norm_num)) listHeightLog.le
  have hPowEqLeMulOfOneLeLeft_7 : T ^ 6 ≤ Y := by rw [differentiableOnBall_3]; exact le_mul_of_one_le_left subgroupInProof_18.le hh1Impl
  have hLogEqBy_16 : h ≤ Y := by rw [differentiableOnBall_3]; exact le_mul_of_one_le_right listHeightLog.le hPowEqLeSelfPow_9
  have hHahnSeriesIdentity : 1 ≤ Y := by linarith
  have hS : S = h ^ 3 * T ^ 3 := by rw [hSd, mul_pow]
  have containsSpecialLinearLog : Q ^ 11 * Y ≤ S / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num), hS, differentiableOnBall_3]
    have e0 : (10 : ℝ) ^ 9 ≤ Q ^ 2 := by linarith [mul_le_mul hLogEqBy_43 hLogEqBy_43 (by norm_num) hAevalGtElim.le]
    have e1 : Q ^ 11 * 10 ^ 9 ≤ T :=
      calc Q ^ 11 * 10 ^ 9 ≤ Q ^ 11 * Q ^ 2 := mul_le_mul_of_nonneg_left e0 (pow_pos hAevalGtElim 11).le
        _ = Q ^ 13 := by ring
        _ ≤ T := hQp 13 (by norm_num)
    have e2 : T ^ 4 ≤ h ^ 2 :=
      ((pow_le_pow_right₀ coefficientNormInProof (by norm_num : 4 ≤ 10)).trans hPowEqPowLePowRight_38).trans
        (le_self_pow₀ hh1Impl (by norm_num))
    calc Q ^ 11 * (h * T ^ 6) * 10 ^ 9 = (Q ^ 11 * 10 ^ 9) * (h * T ^ 6) := by ring
      _ ≤ T * (h * T ^ 6) := mul_le_mul_of_nonneg_right e1 (mul_pos listHeightLog subgroupInProof_18).le
      _ = h * T ^ 3 * T ^ 4 := by ring
      _ ≤ h * T ^ 3 * h ^ 2 := mul_le_mul_of_nonneg_left e2 (mul_pos listHeightLog (pow_pos hT0Impl 3)).le
      _ = h ^ 3 * T ^ 3 := by ring
  have hTS : T ≤ S := by
    rw [hS]
    have coefficientNormMvPolynomial : T ≤ T ^ 3 := le_self_pow₀ coefficientNormInProof (by norm_num)
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) hh1Impl) (pow_pos hT0Impl 3).le]
  have hPowEqBy_122 : T ^ 8 ≤ S := by
    rw [hS]
    calc T ^ 8 ≤ T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      _ ≤ h := hPowEqPowLePowRight_38
      _ ≤ h ^ 3 := le_self_pow₀ hh1Impl (by norm_num)
      _ ≤ h ^ 3 * T ^ 3 := le_mul_of_one_le_right (pow_pos listHeightLog 3).le (one_le_pow₀ coefficientNormInProof)
  have hPowLeT_3 : (10 : ℝ) ^ 9 ≤ T := by
    have := hQp 2 (by norm_num); linarith [mul_le_mul hLogEqBy_43 hLogEqBy_43 (by norm_num) hAevalGtElim.le]
  have hPowEqBy_121 : S ^ 140 ≤ Λ := by
    rw [hSd, ← pow_mul]; exact (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)).trans hΛ
  refine ⟨Q, u, X, Y, ?_⟩
  unfold SqrtLogCondition
  exact ⟨hNatDegreeLeN_2, hud, hDerivativeIdentity_3, differentiableOnBall_3, hK, hOneStrictBound_2, hT0Impl, coefficientNormInProof, hr0, hC0Impl, hTBound_3, hLogEqBy_43, hAevalGtElim, hQ1Impl, hMulEqBy_53, hQp,
    hleInProof, hQs, hSqrt_5, hPowEqPowLePowRight_38, listHeightLog, hh1Impl, ht0Impl, ht1Impl, hValueNeZero_16, hSqrt_4, hByIdentity_8, hOneStrictBound_5, hOneDivPosIdentity_2, hAevalEqPow, hMulEqMulOneDivCancel,
    hu0, hAevalEqZero_3, hu1, logNumberField_3, hInvPosIdentity_4, hIdealGtElim, hMulLeMulOfNonnegRightIdentity_27, htu, onePosFinrank, hPowEqMul_5, hPowIdentity_161, hLogEqBy_64, hMulEqOneLeMulOfOneLeOfOneLe, hLogBound_42, hLogBound_44,
    hLogEqLogNonneg_40, hLogIdentity_100, hMulEqMulNonneg_25, hPowEqMulLeMul_6, hs0, hs2Impl, hs1, hSupportEqMemCoe, hσ1, algebraMapInProof_167, cardInProof_130, hlam, hLogEqLogNonneg_22, hLogEqLogLeLog_17, hLamNonneg_2,
    hLogIdentity_146, hr2Impl, hPowEqLeSelfPow_17, hSideEqMulNonneg, hUnpairPairIdentity_2, extInProof_16, hSqrt_6, hCastNonnegIdentity_12, hUnpairPairEqMulLeMulOfNonnegLeft, hUnpairPairEqDivLeIff, hUnpairPairEqDivNonneg, hLogEqLogNonneg_11, hLogEqBy_86, hUnpairPairEqBy,
    hUnpairPairEqDivNonneg_2, hSqrtEqSqrtNonneg_4, hSqrtEqBy_13, hSqrtEqSqrtLeSqrt_4, hr3Impl, hSqrtEqOneLeMulOfOneLeOfOneLe, hSqrtEqBy_8, hSqrtEqMulPow, subgroupInProof_18, hPowEqLeSelfPow_9, hY0Impl, hMulEqBy_55, hPowEqLeMulOfOneLeLeft_7, hLogEqBy_16,
    hHahnSeriesIdentity, hS, containsSpecialLinearLog, hTS, hPowEqBy_122, hPowLeT_3, hPowEqBy_121⟩

end ArtinLSeries.RampProfiles.LeOfPowLePowLeftSqrtTheory.SubIsomFinIsomData
