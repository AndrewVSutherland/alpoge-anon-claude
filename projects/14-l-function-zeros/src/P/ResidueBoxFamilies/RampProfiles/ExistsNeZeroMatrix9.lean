module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses
public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.ResidueBoxFamilies.RampProfiles.HjjMulLeMul
public import P.ResidueBoxFamilies.RampProfiles.LogLeOfApply

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem existsNeZeroMatrix_2 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → MatrixInProof)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    OrderReductionHypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em →
    ∀ Y : NeZeroMatrixSubringBoxData w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ subringInProof_5 neZeroSubring em,
    ∃ (hMinGt : ∀ α, NeZeroFamZModCellData w sc q ((matrixInProof_146 (a α) (1 / 2)).of_applyInProof h η))
      (minInProof_12 : ∀ α, NeZeroFamZModCellData w sc q₂ ((matrixInProof_111 (a α) (1 / 2)).of_applyInProof h η)),
    (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (hMinGt α)) ∧ (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (minInProof_12 α)) ∧
    CondSuccCondition (ResidueFamilyEstimates.famZMod_4 (1 / 2) (fun _ : σ => q₂) Y.y) (FamImpl.box (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl) (FamImpl.productSubmodules fun α => (minInProof_12 α).toFamImpl))
      ((e + ResidueFamilyEstimates.oneInProof sc 9) * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨hYInProof_7, hG⟩ := CeilNonnegThinTheory.logLeOfApply hH
  refine ⟨max hYInProof_7 20, fun ce hce => ?_⟩
  obtain ⟨cG, rangeConst⟩ := hG ce (le_trans (le_max_left _ _) hce)
  refine ⟨max cG 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y
  have hLeTransIdentity_26 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have hLeTransIdentity_82 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have hCoeffMemSubring := rangeConst c (le_trans (le_max_left _ _) hc)
  have hLe_50 : (100 : ℝ) ≤ Θ := H.step.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hLe_50
  have hpowImpl : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 hLeTransIdentity_82) H.step.pow_le
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have key2Impl : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hT0Impl.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)) hpowImpl
  have hMulEqMulLeMulOfNonnegRight_2 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have key : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hByIdentity : ResidueFamilyEstimates.TendstoNhdsCondition sc := by
    unfold ResidueFamilyEstimates.TendstoNhdsCondition
    refine ⟨?_, le_trans H.step.oneLeMulOfOneLeOfOneLe key, ?_⟩
    · calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
        _ ≤ Θ ^ 3000 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
        _ ≤ sc.T := hpowImpl
    · rw [H.isDedekindDomainNeIsIntegral.fderivEqElim, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT0Impl.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hLeTransIdentity_26)
  have cardInProof_130 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := H.step.names.trans key
  have hPowEqPowLePowRight_4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hLeTransIdentity_80 : (q₃ : ℝ) ≤ q₁' := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10) H.hPowBound_39
  have hLeTransIdentity_151 : (q₁' : ℝ) ≤ q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10) H.hPowBound_40
  have hLeTransIdentity_60 : (q₂ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10) H.hPowLeQ_2
  have hAndInProof : (q₃ : ℝ) ≤ q₂ := hLeTransIdentity_80.trans hLeTransIdentity_151
  have hAndInProof_2 : (q₃ : ℝ) ≤ q := hAndInProof.trans hLeTransIdentity_60
  have hq0Impl : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hCastPosIdentity_6 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have hPowIdentity_554 : (q₂ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) hCastPosIdentity_6.le) H.hPowLeQ_2
  have hlq : Real.log q ≤ Θ := H.hCardBound
  have hLogEqLogLeLog_14 : Real.log q₂ ≤ Θ := (Real.log_le_log hCastPosIdentity_6 hLeTransIdentity_60).trans H.hCardBound
  have hLogBound_37 : Real.log sc.T ≤ Θ := by
    have h1 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) H.isDedekindDomainNeIsIntegral.hPowLeH
    calc Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hT0Impl (le_mul_of_one_le_left hT0Impl.le h1)
      _ ≤ Θ := H.step.hT
  have hLogIdentity_3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨N, hN1, hNpos, hLogBound_38⟩ : ∃ N : ℕ, sc.T ≤ N ∧ (0 : ℝ) < N ∧ Real.log N ≤ 1 + Θ := by
    refine ⟨⌈sc.T⌉₊, Nat.le_ceil _, lt_of_lt_of_le hT0Impl (Nat.le_ceil _), ?_⟩
    have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by have := Nat.ceil_lt_add_one hT0Impl.le; linarith
    calc Real.log ⌈sc.T⌉₊ ≤ Real.log (2 * sc.T) := Real.log_le_log (lt_of_lt_of_le hT0Impl (Nat.le_ceil _)) hN2
      _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) hT0Impl.ne'
      _ ≤ 1 + Θ := by linarith
  have hNBound_4 : 0 < N := Nat.cast_pos.mp hNpos
  obtain ⟨Q, hAevalGtElim, hQ, hLogInProof_13⟩ : ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ 11 * Θ + 10 := by
    refine ⟨q * N ^ 10, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (pow_pos hNBound_4 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0Impl.le hN1 10) hq0Impl.le
    · push_cast
      rw [Real.log_mul hq0Impl.ne' (pow_ne_zero _ hNpos.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q := ⟨hAevalGtElim.ne'⟩
  have hQPos : (0 : ℝ) < Q := Nat.cast_pos.mpr hAevalGtElim
  obtain ⟨Q₂, hCastPosIdentity_3, hQ₂, hYInProof_8⟩ : ∃ Q₂ : ℕ, 0 < Q₂ ∧ (Q : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      Real.log Q₂ ≤ 21 * Θ + 20 := by
    refine ⟨Q * N ^ 10, Nat.mul_pos hAevalGtElim (pow_pos hNBound_4 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0Impl.le hN1 10) hQPos.le
    · push_cast
      rw [Real.log_mul hQPos.ne' (pow_ne_zero _ hNpos.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q₂ := ⟨hCastPosIdentity_3.ne'⟩
  have logInProof_156 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogIdentity_90 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLeTransIdentity_153 : (q₃ : ℝ) ≤ Q := hAndInProof_2.trans (le_trans (le_mul_of_one_le_right hq0Impl.le hExpBound_10) hQ)
  have hLeTransIdentity_126 : (q₃ : ℝ) ≤ Q₂ := hLeTransIdentity_153.trans (le_trans (le_mul_of_one_le_right hQPos.le hExpBound_10) hQ₂)
  have matrixSubmoduleSubmodule : ∀ P : MatrixInProof, P.SubringLamCondition m 0 (logInProof_3 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.of_applyInProof h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₃ : ℝ) ≤ Q' → Real.log Q' ≤ Θ → ∃ ζ : NeZeroFamZModCellData w sc Q' f, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (hCoeffMemSubring Θ B x w sc h η (Fintype.card σ) m q₃ H.isDedekindDomainNeIsIntegral H.step H.natAbsLeSubgroup H.hPowBound_38 P hP).1 Q' h1 h2
  have hLoLeLog : ∀ P : MatrixInProof, P.SubringLamCondition m 0 (logInProof_3 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.of_applyInProof h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₃ : ℝ) ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.AtTopMeasureCondition sc Q' f) := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (hCoeffMemSubring Θ B x w sc h η (Fintype.card σ) m q₃ H.isDedekindDomainNeIsIntegral H.step H.natAbsLeSubgroup H.hPowBound_38 P hP).2 Q' h1
      (h2.trans hPowEqPowLePowRight_4)
  have ha := H.forAllData_2
  obtain ⟨ζ, hζ, valuationAlgebraMap_5⟩ := Y.isOpenMemTarget
  suffices hkeyImpl : ∀ (am ar : σ → ℕ → ℝ → ℝ≥0),
      am = (fun α j μ => min ((a α).of_applyInProof h η j μ) (1 / 2)) →
      ar = (fun α j μ => (a α).of_applyInProof h η j μ - 1 / 2) →
      ∃ (hMinGt : ∀ α, NeZeroFamZModCellData w sc q (am α)) (minInProof_12 : ∀ α, NeZeroFamZModCellData w sc q₂ (ar α)),
        (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (hMinGt α)) ∧ (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (minInProof_12 α)) ∧
        CondSuccCondition (ResidueFamilyEstimates.famZMod_4 (1 / 2) (fun _ : σ => q₂) Y.y)
          (FamImpl.box (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl) (FamImpl.productSubmodules fun α => (minInProof_12 α).toFamImpl))
          ((e + ResidueFamilyEstimates.oneInProof sc 9) * Real.sqrt (Fintype.card σ)) by
    exact hkeyImpl (fun α => (matrixInProof_146 (a α) (1 / 2)).of_applyInProof h η) (fun α => (matrixInProof_111 (a α) (1 / 2)).of_applyInProof h η)
      (funext fun α => HjjMinLeMinTheory.ofApplyEqMin _ _ _ _) (funext fun α => HjjMinLeMinTheory.ofApplyIdentity_3 _ _ _ _)
  intro am ar ham completionEqZero
  subst ham completionEqZero
  choose hMinGt hPowEqOne using fun α => matrixSubmoduleSubmodule _ (HjjMinLeMinTheory.hjjMinLeMin (ha α) (1 / 2)) _
    (HjjMinLeMinTheory.ofApplyEqMin (a α) (1 / 2) h η) q hAndInProof_2 hlq
  choose minInProof_12 minInProof_13 using fun α => matrixSubmoduleSubmodule _ (HjjMinLeMinTheory.hjjTsubLeTsubRight (ha α) (1 / 2)) _
    (HjjMinLeMinTheory.ofApplyIdentity_3 (a α) (1 / 2) h η) q₂ hAndInProof hLogEqLogLeLog_14
  choose minInProof_14 minInProof_15 using fun α => matrixSubmoduleSubmodule _ (HjjMinLeMinTheory.hjjTsubLeTsubRight (ha α) (1 / 2)) _
    (HjjMinLeMinTheory.ofApplyIdentity_3 (a α) (1 / 2) h η) q hAndInProof_2 hlq
  choose minInProof_17 minInProof_16 using fun α => matrixSubmoduleSubmodule _ (HjjMinLeMinTheory.hjjMulLeMul (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
    (HjjMinLeMinTheory.ofApplyIdentity_5 (1 / 2) (a α) h η) q hAndInProof_2 hlq
  choose minInProof_18 minInProof_19 using fun α => matrixSubmoduleSubmodule _ (HjjMinLeMinTheory.h1H2 (ha α) (HjjMinLeMinTheory.hjjMinLeMin (ha α) (1 / 2))) _
    (HjjMinLeMinTheory.ofApplyIdentity_7 (a α) (1 / 2) h η) q hAndInProof_2 hlq
  choose minInProof_20 minInProof_21 using fun α => matrixSubmoduleSubmodule _ (HjjMinLeMinTheory.h1H2 (ha α) (HjjMinLeMinTheory.hjjTsubLeTsubRight (ha α) (1 / 2))) _
    (HjjMinLeMinTheory.ofApplyIdentity_6 (a α) (1 / 2) h η) q hAndInProof_2 hlq
  have hYInProof := fun α => And.intro (hLoLeLog _ (ha α) _ rfl Q hLeTransIdentity_153 logInProof_156)
    (And.intro (hLoLeLog _ (HjjMinLeMinTheory.hjjMinLeMin (ha α) (1 / 2)) _ (HjjMinLeMinTheory.ofApplyEqMin (a α) (1 / 2) h η) Q hLeTransIdentity_153 logInProof_156)
      (hLoLeLog _ (HjjMinLeMinTheory.hjjTsubLeTsubRight (ha α) (1 / 2)) _ (HjjMinLeMinTheory.ofApplyIdentity_3 (a α) (1 / 2) h η) Q hLeTransIdentity_153 logInProof_156))
  have hYInProof_3 := fun α => And.intro
    (hLoLeLog _ (HjjMinLeMinTheory.hjjMulLeMul (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
      (HjjMinLeMinTheory.ofApplyIdentity_5 (1 / 2) (a α) h η) Q hLeTransIdentity_153 logInProof_156)
    (And.intro (hLoLeLog _ (HjjMinLeMinTheory.h1H2 (ha α) (HjjMinLeMinTheory.hjjMinLeMin (ha α) (1 / 2))) _
        (HjjMinLeMinTheory.ofApplyIdentity_7 (a α) (1 / 2) h η) Q hLeTransIdentity_153 logInProof_156)
      (hLoLeLog _ (HjjMinLeMinTheory.h1H2 (ha α) (HjjMinLeMinTheory.hjjTsubLeTsubRight (ha α) (1 / 2))) _
        (HjjMinLeMinTheory.ofApplyIdentity_6 (a α) (1 / 2) h η) Q hLeTransIdentity_153 logInProof_156))
  have hYInProof_4 := fun α => hLoLeLog _ (HjjMinLeMinTheory.hjjMinLeMin (ha α) (1 / 2)) _
    (HjjMinLeMinTheory.ofApplyEqMin (a α) (1 / 2) h η) Q₂ hLeTransIdentity_126 hLogIdentity_90
  have hByIdentity_123 : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) sc.tEqLeSelfPowLe
    norm_num at h1 ⊢
    linarith
  have hsplit := ResidueFamilyEstimates.neZeroCard_2 (w := w) (sc := sc) (q := fun _ : σ => q) (q' := fun _ : σ => q₂)
    (Q := fun _ : σ => Q) (a := fun α => (a α).of_applyInProof h η) (θ := 1 / 2) hByIdentity_123 (by norm_num) hByIdentity cardInProof_130
    ζ hMinGt minInProof_12 minInProof_14 hζ hPowEqOne minInProof_13 minInProof_15 minInProof_17 minInProof_18 minInProof_20 minInProof_16 minInProof_19 minInProof_21 (fun _ => hPowIdentity_554) (fun _ => hQ) (fun _ => logInProof_156)
    hYInProof hYInProof_3 (fun _ : σ => Q₂) (fun _ => hQ₂) (fun _ => hLogIdentity_90) hYInProof_4
  have hOneBound_24 := ResidueFamilyEstimates.CondSuccCondition.famZMod_4 (q' := fun _ : σ => q₂) (1 / 2) valuationAlgebraMap_5
  have hErrBound : ResidueFamilyEstimates.artinLSeries_4 sc ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    unfold ResidueFamilyEstimates.artinLSeries_4 ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hs : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  refine ⟨hMinGt, minInProof_12, hPowEqOne, minInProof_13, fun X hX => ?_⟩
  refine (dist_triangle _ ((ResidueFamilyEstimates.famZMod_4 (1 / 2) (fun _ : σ => q₂) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)).Y X) _).trans
    ((add_le_add (hOneBound_24 X hX) (hsplit X hX)).trans ?_)
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hErrBound hs)

end ArtinLSeries.RampProfiles.PowLeNamesTheory
