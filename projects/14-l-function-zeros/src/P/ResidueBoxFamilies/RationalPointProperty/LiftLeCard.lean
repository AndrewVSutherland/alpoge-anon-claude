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
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.FamSmul
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.CoefficientNormLeTrans
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeries
public import P.ResidueBoxFamilies.RationalPointProperty.LogLeOfApply
public import P.ResidueBoxFamilies.RationalPointProperty.UnfoldDsimp

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BaseBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter ArtinLSeries.Base

set_option maxHeartbeats 800000 in
theorem liftLeCard (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc W ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η), (∀ α, NeZeroSubmoduleZModData (ζ α)) →
        Le zMod_2 (FamImpl.smul 5 (famZMod_2 (1 / 5) (fun _ : matrixInProof_2 κ m => W) y)) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (5 * e₁ + 5 * e + oneInProof sc 9) := by
  obtain ⟨hScIdentity_24, hC⟩ := ExistsPrimeLtAndLeTwoMulFloorPosTheory.logLeOfApply_2 hH
  refine ⟨hScIdentity_24, fun ce hce => ?_⟩
  obtain ⟨cS, c₁, hSup⟩ := hC ce hce
  refine ⟨cS + 30, c₁ + cS + 3000, fun C c hIntegrableGtMul hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hSt W _ hWDvdN hToRealEqBy y R' D o U δ e₁ S Λ e minLeMinRight_10 minLeMinRight_11 minLeMinRight_6 minLeMinRight_9 _ho hLe_112 minLeMinRight_12
    injectiveInProof_273 hValueNonneg_23 hΛ hS minLeMinRight_5 minLeMinRight_8 minLeMinRight_2 hmodImpl minLeMinRight_3 hle ζ minLeMinRight
  classical
  have hT := hSt.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < sc.T := by linarith
  have hLe_50 : 100 ≤ Θ := hSt.leTransLe
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hPowEqLeTrans : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 3) ^ 1000 ≤ sc.T := by
      rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hSt.hPowBound_11
    simpa using OneDivMulCancelMulOneDivCancelTheory.aLePow_5 (pow_nonneg hFrameIdentity_4 3) hT0Impl.le (N := 1000) (by norm_num) h1
  set X := sc.T ^ (1 / 1000 : ℝ) with hX
  have hClosedBallMembership : 0 ≤ X := Real.rpow_nonneg hT0Impl.le _
  have hPowEqLeSelfPow_60 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hPowEqPowLePowRight_79 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hSqrtBound_6 : Θ ≤ X := by linarith
  have hPowLtPowIffRight : 100 ≤ X := by linarith
  have hNormLeT : X * X ≤ sc.T := by
    rw [hX, ← Real.rpow_add hT0Impl]
    calc sc.T ^ ((1 / 1000 : ℝ) + 1 / 1000) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hMulLeMulLeftIdentity : X ≤ sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right hPowLtPowIffRight hClosedBallMembership
    linarith
  have hPowBound_3 : Θ ≤ sc.T / 4 := by linarith
  have hLogBound_37 : Real.log sc.T ≤ Θ := by
    have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hSt.isDedekindDomainNeIsIntegral.hPowLeH
    have h2 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hT0Impl (le_mul_of_one_le_left hT0Impl.le hh1Impl)
    linarith [hSt.hLogBound_11]
  have hLogEqLogNonneg_5 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hε0 : 0 < ε := hSt.ε_pos
  have hPolynomialGtAlgebraMap : (0 : ℝ) < W := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne W)
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hPowEqPowPos_43 : (0 : ℝ) < sc.T ^ 10 := pow_pos hT0Impl 10
  have hLeTransIdentity_159 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right hPolynomialGtAlgebraMap.le hExpBound_10) hWDvdN
  have hLogEqLeTrans_2 : Real.log W ≤ Θ := le_trans (Real.log_le_log hPolynomialGtAlgebraMap hLeTransIdentity_159) hSt.expBound_3
  have hLogIdentity_329 : Real.log W ≤ sc.T / 4 := by linarith
  have hσ : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ X := by
    have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by simp [matrixInProof_2]
    rw [hcard]
    have hm1 : (m : ℝ) + 1 ≤ Θ * Θ := by
      have := mul_le_mul_of_nonneg_right hLe_50 hFrameIdentity_4
      linarith [hSt.realInProof_9]
    have := mul_le_mul hSt.realInProof_13 hm1 (by positivity) hFrameIdentity_4
    linarith
  have hs : Real.sqrt (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ X := by
    calc Real.sqrt (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ X by linarith) hClosedBallMembership
          linarith)
      _ = X := Real.sqrt_sq hClosedBallMembership
  have expInProof_148 : (1 : ℝ) ≤ 16 / ε := by rw [le_div_iff₀ hε0]; linarith [hSt.cardDepLe]
  have hM1 : (1 : ℝ) ≤ (16 / ε) ^ m * sc.T ^ cS := one_le_mul_of_one_le_of_one_le (one_le_pow₀ expInProof_148) (one_le_pow₀ coefficientNormInProof)
  have hM0Impl : (0 : ℝ) ≤ (16 / ε) ^ m := pow_nonneg (by linarith) _
  have hPowIdentity_940 : (16 / ε) ^ m * sc.T ^ cS ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by omega)) hM0Impl) hToRealEqBy
  have hsplit : sc.T ^ c = sc.T ^ cS * sc.T ^ 10 * sc.T ^ (c - cS - 10) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hLeTransIdentity_9 : sc.T ≤ sc.T ^ (c - cS - 10) := le_self_pow₀ coefficientNormInProof (by omega)
  have hT2Impl : (2 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hdivImpl : 2 * ((16 / ε) ^ m * sc.T ^ cS) ≤ (W : ℝ) / sc.T ^ 10 := by
    rw [le_div_iff₀ hPowEqPowPos_43]
    have hn : 0 ≤ (16 / ε) ^ m * sc.T ^ cS * sc.T ^ 10 :=
      mul_nonneg (mul_nonneg hM0Impl (pow_nonneg hT0Impl.le _)) hPowEqPowPos_43.le
    have := mul_le_mul_of_nonneg_left (le_trans hT2Impl hLeTransIdentity_9) hn
    calc 2 * ((16 / ε) ^ m * sc.T ^ cS) * sc.T ^ 10
        ≤ (16 / ε) ^ m * (sc.T ^ cS * sc.T ^ 10 * sc.T ^ (c - cS - 10)) := by linarith
      _ = (16 / ε) ^ m * sc.T ^ c := by rw [hsplit]
      _ ≤ W := hToRealEqBy
  set W₁ := ⌊(W : ℝ) / sc.T ^ 10⌋₊ with hW₁
  have hPowEqBy_574 : (16 / ε) ^ m * sc.T ^ cS ≤ W₁ := by
    have := Nat.sub_one_lt_floor ((W : ℝ) / sc.T ^ 10)
    linarith
  have hByIdentity_452 : 0 < W₁ := by
    have : (0 : ℝ) < W₁ := by linarith
    exact_mod_cast this
  have : NeZero W₁ := ⟨hByIdentity_452.ne'⟩
  have hPowEqBy_605 : (W₁ : ℝ) * sc.T ^ 10 ≤ W := by
    have := Nat.floor_le (div_nonneg hPolynomialGtAlgebraMap.le hPowEqPowPos_43.le)
    rwa [le_div_iff₀ hPowEqPowPos_43] at this
  have hLeTransIdentity_124 : (W₁ : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10) hPowEqBy_605
  have hLogEqLeTrans_10 : Real.log W₁ ≤ sc.T / 4 := le_trans (Real.log_le_log (by exact_mod_cast hByIdentity_452) hLeTransIdentity_124) hLogIdentity_329
  have hPowIdentity_710 : (W₁ : ℝ) * sc.T ^ 4 ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (Nat.cast_nonneg _)) hPowEqBy_605
  set lo : ℝ := ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T with hlo
  have hAlgebraMapDistinct_3 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have hHint : lo ≤ (cS + 3) * Θ := by
    have h3 : (cS : ℝ) * Real.log sc.T ≤ cS * Θ := mul_le_mul_of_nonneg_left hLogBound_37 hAlgebraMapDistinct_3
    have h1 := hSt.hLogBound_18
    have h2 := hSt.hLogBound_28
    rw [hlo]
    linarith
  have hPowEqLeSelfPow_13 : (cS : ℝ) + 30 ≤ Θ := by
    have h1 := hSt.realInProof_20
    have h2 : ((cS + 30 : ℕ) : ℝ) ≤ C := by exact_mod_cast hIntegrableGtMul
    push_cast at h2
    linarith
  have hLogEqLogNatCastNonneg_13 : 0 ≤ Real.log (W : ℝ) := Real.log_natCast_nonneg W
  obtain ⟨Q, hQPos, hPosOfNeZeroIdentity, hLogIdentity_16⟩ :=
    OneDivMulCancelMulOneDivCancelTheory.logPos_31 (max (max lo (Real.log W + 10 * Real.log sc.T)) 0) (le_max_right _ _)
  have : NeZero Q := ⟨hQPos.ne'⟩
  have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast hQPos
  have hLogEqLeTrans_3 : lo ≤ Real.log Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hPosOfNeZeroIdentity
  have hLogIdentity_297 : Real.log W + 10 * Real.log sc.T ≤ Real.log Q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hPosOfNeZeroIdentity
  have hWLePow : (W : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [← Real.log_le_log_iff (mul_pos hPolynomialGtAlgebraMap hPowEqPowPos_43) hAevalGtElim, Real.log_mul hPolynomialGtAlgebraMap.ne' hPowEqPowPos_43.ne', Real.log_pow]
    push_cast
    linarith
  have hMulEqMulNonneg_92 : 0 ≤ (cS : ℝ) * Θ := mul_nonneg hAlgebraMapDistinct_3 hFrameIdentity_4
  have hPowEqMulNonneg : ((cS : ℝ) + 30) * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hPowEqLeSelfPow_13 hFrameIdentity_4
  have hA : max (max lo (Real.log W + 10 * Real.log sc.T)) 0 ≤ (cS + 14) * Θ := by
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have hLogLePow_11 : Real.log Q ≤ X := by linarith
  have hLogEqLeTrans_11 : Real.log Q ≤ sc.T / 4 := le_trans hLogLePow_11 hMulLeMulLeftIdentity
  have hLogEqLogNatCastNonneg_15 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  obtain ⟨Q₂, hPosOfNeZeroIdentity_4, hExpEqCastPow, hLogIdentity_26⟩ :=
    OneDivMulCancelMulOneDivCancelTheory.logPos_31 (Real.log Q + 10 * Real.log sc.T) (add_nonneg hLogEqLogNatCastNonneg_15 (mul_nonneg (by norm_num) hLogEqLogNonneg_5))
  have : NeZero Q₂ := ⟨hPosOfNeZeroIdentity_4.ne'⟩
  have hCastPosIdentity_3 : (0 : ℝ) < Q₂ := by exact_mod_cast hPosOfNeZeroIdentity_4
  have hLeTransIdentity_31 : (Q : ℝ) * sc.T ^ 10 ≤ Q₂ := by
    rw [← Real.log_le_log_iff (mul_pos hAevalGtElim hPowEqPowPos_43) hCastPosIdentity_3, Real.log_mul hAevalGtElim.ne' hPowEqPowPos_43.ne', Real.log_pow]
    push_cast
    linarith
  have hLogLePow_18 : Real.log Q₂ ≤ X := by linarith
  have hLogIdentity_214 : lo ≤ Real.log Q₂ := by linarith
  have hLogEqLeTrans_15 : Real.log Q₂ ≤ sc.T / 4 := le_trans hLogLePow_18 hMulLeMulLeftIdentity
  have supp : ∀ (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → (∀ t, t ≤ 1 → f t ≤ 1) → ∀ (α : matrixInProof_2 κ m)
      (b : ℕ → ℝ → ℝ≥0), b = (fun j μ => f ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η j μ)) →
      (∀ (Q' : ℕ) [NeZero Q'], lo ≤ Real.log Q' → Real.log Q' ≤ sc.T / 4 → Nonempty (w.AtTopMeasureCondition sc Q' b)) ∧
      ∀ (q : ℕ) [NeZero q], (16 / ε) ^ m * sc.T ^ cS ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ' : NeZeroFamZModCellData w sc q b, NeZeroSubmoduleZModData ζ' := by
    intro f rEqZero hmono hle1 α b hb
    subst hb
    have hP := hSup C c (by omega) B x w sc h η ε Θ m κ kl hMap N R hSt _
      (ArtinLSeries.RampProfiles.PowLeNamesTheory_2.HjjCompAntitoneTheory.matrixGt_15 (OneDivMulCancelMulOneDivCancelTheory.unfoldDsimp kl hMap m α.2) f rEqZero hmono hle1)
    rw [ArtinLSeries.RampProfiles.PowLeNamesTheory_2.HjjCompAntitoneTheory.matrixEqOfApply_2 _ f rEqZero] at hP
    exact hP
  have hMulEqMulLeMulOfNonnegLeft_5 : ∀ {a b : ℝ≥0}, a ≤ b → ∀ c : ℝ≥0, c * a ≤ c * b := fun h c => mul_le_mul_of_nonneg_left h zero_le
  have hExpBound_9 : (1 / 2 : ℝ≥0) * 1 ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have hAddEqNNReal : (1 / 2 : ℝ≥0) * (1 + 1) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have hPowBound_96 : (5 : ℝ≥0) * (1 / 5) ≤ 1 := le_of_eq (mul_one_div_cancel (by norm_num))
  have dualCondition_5 : (1 / 2 : ℝ≥0) * (1 / 5 + 5 * (1 / 5)) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have sAImpl := fun α : matrixInProof_2 κ m => supp (fun t => t) rfl monotone_id (fun t ht => ht) α
    ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η) rfl
  have hMatrixIdentity_134 := fun α : matrixInProof_2 κ m => supp (fun t => min t (1 / 5)) (by simp) (fun a b hab => min_le_min_right _ hab)
    (fun t ht => (min_le_left _ _).trans ht) α (fun m' μ => min ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η m' μ) (1 / 5)) rfl
  have topInProof_71 := fun α : matrixInProof_2 κ m => supp (fun t => t - 1 / 5) (by simp) (fun a b hab => tsub_le_tsub_right hab _)
    (fun t ht => tsub_le_self.trans ht) α (fun m' μ => (matrixInProof_223 kl hMap m α.2).of_applyInProof h η m' μ - 1 / 5) rfl
  have hMatrixIdentity_205 := fun α : matrixInProof_2 κ m => supp (fun t => 1 / 2 * t) (by simp) (fun a b hab => hMulEqMulLeMulOfNonnegLeft_5 hab _)
    (fun t ht => le_trans (hMulEqMulLeMulOfNonnegLeft_5 ht _) hExpBound_9) α ((1 / 2 : ℝ≥0) • (matrixInProof_223 kl hMap m α.2).of_applyInProof h η)
    (by funext j μ; rfl)
  have hMatrixIdentity_36 := fun α : matrixInProof_2 κ m => supp (fun t => 1 / 2 * (t + min t (1 / 5))) (by simp)
    (fun a b hab => hMulEqMulLeMulOfNonnegLeft_5 (add_le_add hab (min_le_min_right _ hab)) _)
    (fun t ht => le_trans (hMulEqMulLeMulOfNonnegLeft_5 (add_le_add ht ((min_le_left _ _).trans ht)) _) hAddEqNNReal) α
    ((1 / 2 : ℝ≥0) • ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η +
      fun m' μ => min ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η m' μ) (1 / 5))) (by funext j μ; rfl)
  have hMeasurableConditionGtPairIdentity := fun α : matrixInProof_2 κ m => supp (fun t => 1 / 2 * (t + (t - 1 / 5))) (by simp)
    (fun a b hab => hMulEqMulLeMulOfNonnegLeft_5 (add_le_add hab (tsub_le_tsub_right hab _)) _)
    (fun t ht => le_trans (hMulEqMulLeMulOfNonnegLeft_5 (add_le_add ht (tsub_le_self.trans ht)) _) hAddEqNNReal) α
    ((1 / 2 : ℝ≥0) • ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η +
      fun m' μ => (matrixInProof_223 kl hMap m α.2).of_applyInProof h η m' μ - 1 / 5)) (by funext j μ; rfl)
  have cardGt := fun α : matrixInProof_2 κ m => supp (fun t => 5 * min t (1 / 5)) (by simp)
    (fun a b hab => hMulEqMulLeMulOfNonnegLeft_5 (min_le_min_right _ hab) _)
    (fun t _ => le_trans (hMulEqMulLeMulOfNonnegLeft_5 (min_le_right _ _) _) hPowBound_96) α
    ((5 : ℝ≥0) • fun m' μ => min ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η m' μ) (1 / 5)) (by funext j μ; rfl)
  have hMatrixIdentity_123 := fun α : matrixInProof_2 κ m => supp (fun t => 1 / 2 * (min t (1 / 5) + 5 * min t (1 / 5))) (by simp)
    (fun a b hab => hMulEqMulLeMulOfNonnegLeft_5 (add_le_add (min_le_min_right _ hab)
      (hMulEqMulLeMulOfNonnegLeft_5 (min_le_min_right _ hab) _)) _)
    (fun t _ => le_trans (hMulEqMulLeMulOfNonnegLeft_5 (add_le_add (min_le_right _ _)
      (hMulEqMulLeMulOfNonnegLeft_5 (min_le_right _ _) _)) _) dualCondition_5) α
    ((1 / 2 : ℝ≥0) • ((fun m' μ => min ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η m' μ) (1 / 5)) +
      (5 : ℝ≥0) • fun m' μ => min ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η m' μ) (1 / 5))) (by funext j μ; rfl)
  choose hXInProof_4 hSumPiEquivProdPi using fun α : matrixInProof_2 κ m => (sAImpl α).2 W hPowIdentity_940 hLogIdentity_329
  choose hMinGt hPowEqOne using fun α : matrixInProof_2 κ m => (hMatrixIdentity_134 α).2 W hPowIdentity_940 hLogIdentity_329
  choose minInProof_12 minInProof_13 using fun α : matrixInProof_2 κ m => (topInProof_71 α).2 W₁ hPowEqBy_574 hLogEqLeTrans_10
  choose minInProof_14 minInProof_15 using fun α : matrixInProof_2 κ m => (topInProof_71 α).2 W hPowIdentity_940 hLogIdentity_329
  choose minInProof_17 minInProof_16 using fun α : matrixInProof_2 κ m => (hMatrixIdentity_205 α).2 W hPowIdentity_940 hLogIdentity_329
  choose minInProof_18 minInProof_19 using fun α : matrixInProof_2 κ m => (hMatrixIdentity_36 α).2 W hPowIdentity_940 hLogIdentity_329
  choose minInProof_20 minInProof_21 using fun α : matrixInProof_2 κ m => (hMeasurableConditionGtPairIdentity α).2 W hPowIdentity_940 hLogIdentity_329
  choose matrixInProof_1000 matrixInProof_1010 using fun α : matrixInProof_2 κ m => (hMatrixIdentity_123 α).2 W hPowIdentity_940 hLogIdentity_329
  choose matrixCardGt_2 matrixCardGt_3 using fun α : matrixInProof_2 κ m => (cardGt α).2 W hPowIdentity_940 hLogIdentity_329
  have hValuePos_26 : (sc.T)⁻¹ ≤ ((1 / 5 : ℝ≥0) : ℝ) := by
    have h5 : ((1 / 5 : ℝ≥0) : ℝ) = 5⁻¹ := by norm_num
    rw [h5]
    exact inv_anti₀ (by norm_num) (by linarith [sc.tEqLeSelfPowLe])
  have hθ : (1 / 5 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have h1 : Le zMod_2 y (FamImpl.productSubmodules fun α => (hXInProof_4 α).toFamImpl) e₁ := hle hXInProof_4 hSumPiEquivProdPi
  have h2 := ResidueFamilyEstimates.powNonnegAct (q' := fun _ : matrixInProof_2 κ m => W) (q₁' := fun _ : matrixInProof_2 κ m => W₁) (1 / 5) y
    (FamImpl.productSubmodules fun α => (hXInProof_4 α).toFamImpl) h1 hmodImpl hT hσ (fun _ => hWDvdN) (fun _ => hPowEqBy_605) (fun _ => hPowEqBy_605)
  have h3 := ResidueFamilyEstimates.neZeroCard (q := fun _ : matrixInProof_2 κ m => W) (q' := fun _ : matrixInProof_2 κ m => W₁) (Q := fun _ : matrixInProof_2 κ m => Q)
    (a := fun α => (matrixInProof_223 kl hMap m α.2).of_applyInProof h η) (θ := 1 / 5) hValuePos_26 hθ hT hσ hXInProof_4 hMinGt minInProof_12 minInProof_14 hSumPiEquivProdPi hPowEqOne minInProof_13 minInProof_15
    minInProof_17 minInProof_18 minInProof_20 minInProof_16 minInProof_19 minInProof_21 (fun _ => hPowIdentity_710) (fun _ => hWLePow) (fun _ => hLogLePow_11)
    (fun α => ⟨(sAImpl α).1 Q hLogEqLeTrans_3 hLogEqLeTrans_11, (hMatrixIdentity_134 α).1 Q hLogEqLeTrans_3 hLogEqLeTrans_11, (topInProof_71 α).1 Q hLogEqLeTrans_3 hLogEqLeTrans_11⟩)
    (fun α => ⟨(hMatrixIdentity_205 α).1 Q hLogEqLeTrans_3 hLogEqLeTrans_11, (hMatrixIdentity_36 α).1 Q hLogEqLeTrans_3 hLogEqLeTrans_11, (hMeasurableConditionGtPairIdentity α).1 Q hLogEqLeTrans_3 hLogEqLeTrans_11⟩)
    (fun _ => Q₂) (fun _ => hLeTransIdentity_31) (fun _ => hLogLePow_18) (fun α => (hMatrixIdentity_134 α).1 Q₂ hLogIdentity_214 hLogEqLeTrans_15)
  have h4 := FamilyOperations.actInProof_2 h2 h3
  have h5 := FamilyOperations.actSmul h4 5
  have h6Impl : CondSuccCondition (FamImpl.smul 5 (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl)) (FamImpl.productSubmodules fun α => (matrixCardGt_2 α).toFamImpl)
      (Real.sqrt (∑ _α : matrixInProof_2 κ m, ((1 + ((5 : ℝ≥0) : ℝ)) * oneInProof sc 2) ^ 2)) :=
    ArtinLSeries.RampProfiles.PowLeNamesTheory_2.HjjCompAntitoneTheory.famGtCard_2 5 fun α =>
      ResidueFamilyEstimates.famSmul 5 hWLePow hLogLePow_11 hT ((hMatrixIdentity_134 α).1 Q hLogEqLeTrans_3 hLogEqLeTrans_11).some ((cardGt α).1 Q hLogEqLeTrans_3 hLogEqLeTrans_11).some
        ((hMatrixIdentity_123 α).1 Q hLogEqLeTrans_3 hLogEqLeTrans_11).some (matrixInProof_1010 α) (hPowEqOne α) (matrixCardGt_3 α)
  have h7 := FamilyOperations.actInProof_2 h5 h6Impl
  have hOfApplyIdentity_11 : ∀ α : matrixInProof_2 κ m, (logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η =
      (5 : ℝ≥0) • fun m' μ => min ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η m' μ) (1 / 5) := by
    intro α
    funext j μ
    show MatrixInProof.of_applyInProof _ h η j μ = 5 * min (MatrixInProof.of_applyInProof _ h η j μ) (1 / 5)
    unfold MatrixInProof.of_applyInProof
    split_ifs
    · rw [OneDivMulCancelMulOneDivCancelTheory.minIdentity_7, (matrixEqSubringIdentity_2 kl hMap hSt.m_pos hSt.hLogIdentity α.2 j _).2]
    · simp
  have key : ∀ (b : matrixInProof_2 κ m → ℕ → ℝ → ℝ≥0),
      (∀ α, b α = (5 : ℝ≥0) • fun m' μ => min ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η m' μ) (1 / 5)) →
      ∀ hXInProof_17 : ∀ α, NeZeroFamZModCellData w sc W (b α),
      Le zMod_2 (FamImpl.smul 5 (famZMod_2 (1 / 5) (fun _ : matrixInProof_2 κ m => W) y)) (FamImpl.productSubmodules fun α => (hXInProof_17 α).toFamImpl)
        (5 * e₁ + 5 * e + oneInProof sc 9) := by
    intro b hb hXInProof_17
    obtain rfl : b = fun α => (5 : ℝ≥0) • fun m' μ => min ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η m' μ) (1 / 5) :=
      funext hb
    have h8Impl : CondSuccCondition (FamImpl.productSubmodules fun α => (matrixCardGt_2 α).toFamImpl) (FamImpl.productSubmodules fun α => (hXInProof_17 α).toFamImpl)
        (Real.sqrt (∑ _α : matrixInProof_2 κ m, (2 / sc.T) ^ 2)) :=
      CondSuccCondition.productSubmodules fun α => ResidueFamilyEstimates.coefficientNormLeTrans hWLePow hLogLePow_11 ((cardGt α).1 Q hLogEqLeTrans_3 hLogEqLeTrans_11).some (matrixCardGt_2 α) (hXInProof_17 α)
    have h9Impl := FamilyOperations.actInProof_2 h7 h8Impl
    refine FamilyOperations.actInProof h9Impl ?_
    have hLogEqBy_17 : 0 ≤ oneInProof sc 2 := Real.rpow_nonneg hT0Impl.le _
    rw [ArtinLSeries.RampProfiles.PowLeNamesTheory_2.HjjCompAntitoneTheory.sqrtIdentity_3 (mul_nonneg (by positivity) hLogEqBy_17),
      ArtinLSeries.RampProfiles.PowLeNamesTheory_2.HjjCompAntitoneTheory.sqrtIdentity_3 (div_nonneg (by norm_num) hT0Impl.le)]
    have hr := OneDivMulCancelMulOneDivCancelTheory.powBoundInProof_876 coefficientNormInProof hPowLtPowIffRight (Real.sqrt_nonneg _) hs hΛ hS
    have lamInProof_100 : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
    rw [lamInProof_100]
    unfold oneInProof
    linarith
  exact key _ hOfApplyIdentity_11 ζ

end ArtinLSeries.Base.BaseBoxTheory
