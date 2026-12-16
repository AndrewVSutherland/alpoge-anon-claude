module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses2
public import P.ResidueBoxFamilies.RampProfiles.SubringIdentityIdentity
public import P.ResidueBoxFamilies.RampProfiles.HjjMulLeMul
public import P.ResidueBoxFamilies.RampProfiles.LogLeOfApply
public import P.ResidueBoxFamilies.BoxSideParameters.MulBound
public import P.ResidueBoxFamilies.FamilyClosenessBounds.NeZeroCard
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.FamSmul
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem hjjMulLeMulOfNonnegLeft {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) {c θ : ℝ≥0} (continuousInProof_100 : c * θ ≤ 1) :
    (matrixInProof_299 c (matrixInProof_146 P θ)).SubringLamCondition m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · simp only [matrixInProof_299, matrixInProof_146]
    exact mul_le_mul_of_nonneg_left (min_le_min (h1 k hjj') le_rfl) (by positivity)
  · simp only [matrixInProof_299, matrixInProof_146]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans continuousInProof_100
  · simp [matrixInProof_299, matrixInProof_146, h3 j k hj]
  · refine h4 j k fun h0 => hNeInProof ?_
    simp [matrixInProof_299, matrixInProof_146, h0]

theorem famIdentity_15 {w : PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (c : ℝ≥0) (F : ∀ α, FamImpl w (Γ α)) (X : MixedSampleSpace → ∀ α, Γ α) :
    (FamImpl.smul c (FamImpl.productSubmodules F)).Y X = (FamImpl.productSubmodules fun α => FamImpl.smul c (F α)).Y X := by
  show c • boxSum Finset.univ (fun α => (F α).Y fun o => X o α) =
    boxSum Finset.univ fun α => c • (F α).Y fun o => X o α
  exact ZeroFreeHalfPlane.spanIdentity_3 _ _ _

theorem yInProof_4 {w : PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y y' y'' : FamImpl w Γ} {e e' : ℝ} (h : CondSuccCondition y y' e)
    (h' : CondSuccCondition y' y'' e') : CondSuccCondition y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem aLePow_9 {sc : UltrafilterTendstoAtTopRepData} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) :
    10 * ResidueFamilyEstimates.oneInProof sc 3 + 11 * ResidueFamilyEstimates.oneInProof sc 2 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h23 : ResidueFamilyEstimates.oneInProof sc 2 ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have h21 : (21 : ℝ) ≤ sc.T ^ (1 / 30 : ℝ) := by
    rw [show (1 / 30 : ℝ) = (30 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos (by norm_num) hT0Impl.le (by norm_num),
      show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (le_trans (by norm_num : (21 : ℝ) ^ 30 ≤ 10 ^ 40) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have hsplit : ResidueFamilyEstimates.oneInProof sc 3 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_add hT0Impl]
    congr 1
    ring
  have finsuppSingle_53 : sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ (21 : ℝ)⁻¹ := by
    rw [Real.rpow_neg hT0Impl.le]
    exact inv_anti₀ (by norm_num) (h21.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)))
  have hpos : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    unfold ResidueFamilyEstimates.oneInProof
    positivity
  have h1 : 21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ 1 :=
    calc 21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ 21 * (21 : ℝ)⁻¹ := by gcongr
      _ = 1 := by norm_num
  calc 10 * ResidueFamilyEstimates.oneInProof sc 3 + 11 * ResidueFamilyEstimates.oneInProof sc 2 ≤ 21 * ResidueFamilyEstimates.oneInProof sc 3 := by linarith
    _ = ResidueFamilyEstimates.oneInProof sc 9 * (21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)))                 := by
        rw [hsplit]
        unfold ResidueFamilyEstimates.oneInProof
        ring
    _ ≤ ResidueFamilyEstimates.oneInProof sc 9 * 1 := mul_le_mul_of_nonneg_left h1 hpos
    _ = ResidueFamilyEstimates.oneInProof sc 9 := mul_one _

theorem existsNeZeroMatrix_2 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    OrderReductionHypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em →
    ∀ Y : NeZeroMatrixSubringBoxData w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2))
      (fun α => matrixInProof_139 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ subringInProof_5 neZeroSubring em,
    ∃ ζ : ∀ α : σ₀ × Fin (r + 1), NeZeroFamZModCellData w sc q ((matrixInProof_197 r (g α.1) α.2).of_applyInProof h η),
      (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) ∧
        CondSuccCondition (famBox_8 q₁ Y.y) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
          ((10 * e + ResidueFamilyEstimates.oneInProof sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨hYInProof_7, hG⟩ := PowLeNamesTheory.CeilNonnegThinTheory.logLeOfApply hH
  refine ⟨max hYInProof_7 20, fun ce hce => ?_⟩
  obtain ⟨cG, rangeConst⟩ := hG ce (le_trans (le_max_left _ _) hce)
  refine ⟨max cG 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y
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
  have hPowEqBy : (10 : ℝ) ^ 5000 ≤ sc.T :=
    calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
      _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
      _ ≤ Θ ^ 3000 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
      _ ≤ sc.T := hpowImpl
  have hByIdentity : ResidueFamilyEstimates.TendstoNhdsCondition sc := by
    unfold ResidueFamilyEstimates.TendstoNhdsCondition
    refine ⟨hPowEqBy, le_trans H.step.oneLeMulOfOneLeOfOneLe key, ?_⟩
    rw [H.isDedekindDomainNeIsIntegral.fderivEqElim, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT0Impl.le, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hLeTransIdentity_26)
  have cardInProof_130 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := H.step.names.trans key
  have hPowEqPowLePowRight_4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hq0Impl : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hCastPosIdentity_4 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have hLeTransIdentity_10 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right hCastPosIdentity_4.le hExpBound_10) H.hPowLeQ
  have hPowIdentity_606 : (q₁ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) hCastPosIdentity_4.le) H.hPowLeQ
  have hlq : Real.log q ≤ Θ := H.hCardBound
  have hLogEqLogLeLog_18 : Real.log q₁ ≤ Θ := (Real.log_le_log hCastPosIdentity_4 hLeTransIdentity_10).trans H.hCardBound
  have hLogBound_37 : Real.log sc.T ≤ Θ := by
    have h1 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) H.isDedekindDomainNeIsIntegral.hPowLeH
    calc Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hT0Impl (le_mul_of_one_le_left hT0Impl.le h1)
      _ ≤ Θ := H.step.hT
  have hLogIdentity_3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨N, hN1, hNpos, hLogBound_38⟩ : ∃ N : ℕ, sc.T ≤ N ∧ (0 : ℝ) < N ∧ Real.log N ≤ 1 + Θ := by
    refine ⟨⌈sc.T⌉₊, Nat.le_ceil _, lt_of_lt_of_le hT0Impl (Nat.le_ceil _), ?_⟩
    have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := Nat.ceil_le_two_mul (le_trans (by norm_num) coefficientNormInProof)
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
  have hLeTransIdentity_171 : (q₁ : ℝ) ≤ Q := hLeTransIdentity_10.trans (le_trans (le_mul_of_one_le_right hq0Impl.le hExpBound_10) hQ)
  have hLeTransIdentity_139 : (q₁ : ℝ) ≤ Q₂ := hLeTransIdentity_171.trans (le_trans (le_mul_of_one_le_right hQPos.le hExpBound_10) hQ₂)
  have matrixSubmoduleSubmodule : ∀ P : MatrixInProof, P.SubringLamCondition m 0 (logInProof_3 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.of_applyInProof h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₁ : ℝ) ≤ Q' → Real.log Q' ≤ Θ → ∃ ζ : NeZeroFamZModCellData w sc Q' f, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (hCoeffMemSubring Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q₁ H.isDedekindDomainNeIsIntegral H.step H.natAbsLeSubgroup H.hPowBound_35 P hP).1
      Q' h1 h2
  have hLoLeLog : ∀ P : MatrixInProof, P.SubringLamCondition m 0 (logInProof_3 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.of_applyInProof h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₁ : ℝ) ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.AtTopMeasureCondition sc Q' f) := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (hCoeffMemSubring Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q₁ H.isDedekindDomainNeIsIntegral H.step H.natAbsLeSubgroup H.hPowBound_35 P hP).2
      Q' h1 (h2.trans hPowEqPowLePowRight_4)
  have ha : ∀ α : σ₀ × Fin (r + 1), (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).SubringLamCondition m 0 (logInProof_3 η) := fun α =>
    PowLeNamesTheory.HjjMinLeMinTheory.hjjTsubLeTsubRight (NSideTheory.logInProof_37 H.hOneLeR (fun k => H.depth.1 α.1 k)
      (fun k hk => NSideTheory.logNonneg_16 H.hValuePos_2 H.depth α.1 k hk) α.2) (1 / 2)
  have continuousInProof_100 : (10 : ℝ≥0) * (1 / 10) ≤ 1 := by norm_num
  obtain ⟨ζ, hζ, valuationAlgebraMap_5⟩ := Y.isOpenMemTarget
  suffices hkeyImpl : ∀ ac : σ₀ × Fin (r + 1) → ℕ → ℝ → ℝ≥0,
      ac = (fun α => (10 : ℝ≥0) • fun j μ =>
        min ((matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η j μ) (1 / 10)) →
      ∃ hZeroGe_5 : ∀ α, NeZeroFamZModCellData w sc q (ac α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (hZeroGe_5 α)) ∧
        CondSuccCondition (famBox_8 q₁ Y.y) (FamImpl.productSubmodules fun α => (hZeroGe_5 α).toFamImpl)
          ((10 * e + ResidueFamilyEstimates.oneInProof sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) by
    exact hkeyImpl (fun α => (matrixInProof_197 r (g α.1) α.2).of_applyInProof h η) (funext fun α => by
      rw [oneBoundLeDivIffEq r H.hOneLeR (g α.1) α.2 (Nat.lt_succ_iff.mp α.2.isLt),
        PowLeNamesTheory.HjjMinLeMinTheory.ofApplyIdentity_5, PowLeNamesTheory.HjjMinLeMinTheory.ofApplyEqMin])
  intro ac hac
  subst hac
  choose hMinGt hPowEqOne using fun α => matrixSubmoduleSubmodule _ (PowLeNamesTheory.HjjMinLeMinTheory.hjjMinLeMin (ha α) (1 / 10)) _
    (PowLeNamesTheory.HjjMinLeMinTheory.ofApplyEqMin _ (1 / 10) h η) q hLeTransIdentity_10 hlq
  choose minInProof_12 minInProof_13 using fun α => matrixSubmoduleSubmodule _ (PowLeNamesTheory.HjjMinLeMinTheory.hjjTsubLeTsubRight (ha α) (1 / 10)) _
    (PowLeNamesTheory.HjjMinLeMinTheory.ofApplyIdentity_3 _ (1 / 10) h η) q₁ le_rfl hLogEqLogLeLog_18
  choose minInProof_14 minInProof_15 using fun α => matrixSubmoduleSubmodule _ (PowLeNamesTheory.HjjMinLeMinTheory.hjjTsubLeTsubRight (ha α) (1 / 10)) _
    (PowLeNamesTheory.HjjMinLeMinTheory.ofApplyIdentity_3 _ (1 / 10) h η) q hLeTransIdentity_10 hlq
  choose minInProof_17 minInProof_16 using fun α => matrixSubmoduleSubmodule _
    (PowLeNamesTheory.HjjMinLeMinTheory.hjjMulLeMul (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
    (PowLeNamesTheory.HjjMinLeMinTheory.ofApplyIdentity_5 (1 / 2) _ h η) q hLeTransIdentity_10 hlq
  choose minInProof_18 minInProof_19 using fun α => matrixSubmoduleSubmodule _
    (PowLeNamesTheory.HjjMinLeMinTheory.h1H2 (ha α) (PowLeNamesTheory.HjjMinLeMinTheory.hjjMinLeMin (ha α) (1 / 10))) _
    (PowLeNamesTheory.HjjMinLeMinTheory.ofApplyIdentity_7 _ (1 / 10) h η) q hLeTransIdentity_10 hlq
  choose minInProof_20 minInProof_21 using fun α => matrixSubmoduleSubmodule _
    (PowLeNamesTheory.HjjMinLeMinTheory.h1H2 (ha α) (PowLeNamesTheory.HjjMinLeMinTheory.hjjTsubLeTsubRight (ha α) (1 / 10))) _
    (PowLeNamesTheory.HjjMinLeMinTheory.ofApplyIdentity_6 _ (1 / 10) h η) q hLeTransIdentity_10 hlq
  have hYInProof := fun α => And.intro (hLoLeLog _ (ha α) _ rfl Q hLeTransIdentity_171 logInProof_156)
    (And.intro (hLoLeLog _ (PowLeNamesTheory.HjjMinLeMinTheory.hjjMinLeMin (ha α) (1 / 10)) _
        (PowLeNamesTheory.HjjMinLeMinTheory.ofApplyEqMin _ (1 / 10) h η) Q hLeTransIdentity_171 logInProof_156)
      (hLoLeLog _ (PowLeNamesTheory.HjjMinLeMinTheory.hjjTsubLeTsubRight (ha α) (1 / 10)) _
        (PowLeNamesTheory.HjjMinLeMinTheory.ofApplyIdentity_3 _ (1 / 10) h η) Q hLeTransIdentity_171 logInProof_156))
  have hYInProof_3 := fun α => And.intro
    (hLoLeLog _ (PowLeNamesTheory.HjjMinLeMinTheory.hjjMulLeMul (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
      (PowLeNamesTheory.HjjMinLeMinTheory.ofApplyIdentity_5 (1 / 2) _ h η) Q hLeTransIdentity_171 logInProof_156)
    (And.intro (hLoLeLog _ (PowLeNamesTheory.HjjMinLeMinTheory.h1H2 (ha α) (PowLeNamesTheory.HjjMinLeMinTheory.hjjMinLeMin (ha α) (1 / 10))) _
        (PowLeNamesTheory.HjjMinLeMinTheory.ofApplyIdentity_7 _ (1 / 10) h η) Q hLeTransIdentity_171 logInProof_156)
      (hLoLeLog _ (PowLeNamesTheory.HjjMinLeMinTheory.h1H2 (ha α) (PowLeNamesTheory.HjjMinLeMinTheory.hjjTsubLeTsubRight (ha α) (1 / 10))) _
        (PowLeNamesTheory.HjjMinLeMinTheory.ofApplyIdentity_6 _ (1 / 10) h η) Q hLeTransIdentity_171 logInProof_156))
  have hYInProof_4 := fun α => hLoLeLog _ (PowLeNamesTheory.HjjMinLeMinTheory.hjjMinLeMin (ha α) (1 / 10)) _
    (PowLeNamesTheory.HjjMinLeMinTheory.ofApplyEqMin _ (1 / 10) h η) Q₂ hLeTransIdentity_139 hLogIdentity_90
  have hByIdentity_123 : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) sc.tEqLeSelfPowLe
    norm_num at h1 ⊢
    linarith
  have rangeInProof_117 := ResidueFamilyEstimates.neZeroCard (w := w) (sc := sc) (q := fun _ : σ₀ × Fin (r + 1) => q)
    (q' := fun _ : σ₀ × Fin (r + 1) => q₁) (Q := fun _ : σ₀ × Fin (r + 1) => Q)
    (a := fun α => (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)).of_applyInProof h η) (θ := 1 / 10) hByIdentity_123 (by rw [← NNReal.coe_le_coe]; norm_num)
    hByIdentity cardInProof_130 ζ hMinGt minInProof_12 minInProof_14 hζ hPowEqOne minInProof_13 minInProof_15 minInProof_17 minInProof_18 minInProof_20 minInProof_16 minInProof_19 minInProof_21 (fun _ => hPowIdentity_606) (fun _ => hQ)
    (fun _ => logInProof_156) hYInProof hYInProof_3 (fun _ => Q₂) (fun _ => hQ₂) (fun _ => hLogIdentity_90) hYInProof_4
  have hOneBound_24 := ArtinLSeries.FamilyOperations.CondSuccCondition.famZMod_2 (1 / 10) (fun _ : σ₀ × Fin (r + 1) => q₁) valuationAlgebraMap_5
  have hOfApplyIdentity_6 : ∀ P : MatrixInProof, (matrixInProof_299 10 (matrixInProof_146 P (1 / 10))).of_applyInProof h η =
      (10 : ℝ≥0) • fun j μ => min (P.of_applyInProof h η j μ) (1 / 10) := fun P => by
    rw [PowLeNamesTheory.HjjMinLeMinTheory.ofApplyIdentity_5, PowLeNamesTheory.HjjMinLeMinTheory.ofApplyEqMin]
  have hOfApplyIdentity_12 : ∀ P : MatrixInProof, (matrixInProof_299 (1 / 2) (matrixInProof_146 P (1 / 10) + matrixInProof_299 10 (matrixInProof_146 P (1 / 10)))).of_applyInProof h η =
      (1 / 2 : ℝ≥0) • ((fun j μ => min (P.of_applyInProof h η j μ) (1 / 10)) +
        (10 : ℝ≥0) • fun j μ => min (P.of_applyInProof h η j μ) (1 / 10)) := fun P => by
    rw [PowLeNamesTheory.HjjMinLeMinTheory.matrixEqOfApply, hOfApplyIdentity_6, PowLeNamesTheory.HjjMinLeMinTheory.ofApplyEqMin]
  have subringInProof_56 := fun α => hjjMulLeMulOfNonnegLeft (ha α) continuousInProof_100
  have hSubringIdentity_40 := fun α => PowLeNamesTheory.HjjMinLeMinTheory.h1H2 (PowLeNamesTheory.HjjMinLeMinTheory.hjjMinLeMin (ha α) (1 / 10)) (subringInProof_56 α)
  choose hZeroGe_5 hXInProof using fun α => matrixSubmoduleSubmodule _ (subringInProof_56 α) _ (hOfApplyIdentity_6 _) q hLeTransIdentity_10 hlq
  choose tgInProof_2 tgInProof using fun α => matrixSubmoduleSubmodule _ (hSubringIdentity_40 α) _ (hOfApplyIdentity_12 _) q hLeTransIdentity_10 hlq
  have hsmImpl := fun α => ResidueFamilyEstimates.famSmul 10 hQ logInProof_156 hByIdentity
    (hLoLeLog _ (PowLeNamesTheory.HjjMinLeMinTheory.hjjMinLeMin (ha α) (1 / 10)) _
      (PowLeNamesTheory.HjjMinLeMinTheory.ofApplyEqMin _ (1 / 10) h η) Q hLeTransIdentity_171 logInProof_156).some
    (hLoLeLog _ (subringInProof_56 α) _ (hOfApplyIdentity_6 _) Q hLeTransIdentity_171 logInProof_156).some (hLoLeLog _ (hSubringIdentity_40 α) _ (hOfApplyIdentity_12 _) Q hLeTransIdentity_171 logInProof_156).some
    (tgInProof α) (hPowEqOne α) (hXInProof α)
  have hsmImpl_2 : ∀ α, CondSuccCondition (FamImpl.smul 10 (hMinGt α).toFamImpl) (hZeroGe_5 α).toFamImpl (11 * ResidueFamilyEstimates.oneInProof sc 2) := fun α X hX =>
    ((hsmImpl α) X hX).trans (le_of_eq (by norm_num))
  have hpi := ArtinLSeries.FamilyOperations.CondSuccCondition.productSubmodules hsmImpl_2
  have he2Impl : 0 ≤ 11 * ResidueFamilyEstimates.oneInProof sc 2 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hsum : Real.sqrt (∑ _α : σ₀ × Fin (r + 1), (11 * ResidueFamilyEstimates.oneInProof sc 2) ^ 2) =
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (11 * ResidueFamilyEstimates.oneInProof sc 2) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he2Impl]
  have hb := aLePow_9 hPowEqBy
  have hs : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  refine ⟨hZeroGe_5, hXInProof, fun X hX => ?_⟩
  have h1 := (ArtinLSeries.FamilyOperations.CondSuccCondition.smul 10 (yInProof_4 hOneBound_24 rangeInProof_117)) X hX
  have h2 : dist ((FamImpl.smul 10 (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl)).Y X) ((FamImpl.productSubmodules fun α => (hZeroGe_5 α).toFamImpl).Y X) ≤
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (11 * ResidueFamilyEstimates.oneInProof sc 2) := by
    rw [famIdentity_15]
    exact (hpi X hX).trans (le_of_eq hsum)
  refine (dist_triangle _ ((FamImpl.smul 10 (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl)).Y X) _).trans ?_
  refine (add_le_add h1 h2).trans ?_
  have hbs := mul_le_mul_of_nonneg_right hb hs
  have h10Impl : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
  rw [h10Impl]
  nlinarith [hbs, hs]

end ArtinLSeries.RampProfiles.PowLeNamesTheory_2
