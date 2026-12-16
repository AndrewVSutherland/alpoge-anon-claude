module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses2
public import P.ResidueBoxFamilies.RampProfiles.SubringIdentityIdentity
public import P.ResidueBoxFamilies.RampProfiles.LogLeOfApply3
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeries
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.FamilyClosenessBounds.NeZeroCard
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.FamSmul
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.CoefficientNets.SqrtBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

set_option maxHeartbeats 800000 in
theorem existsNeZeroMatrix_3 (hH : NeZeroMeasurableConditionCondition) : ∃ (naturalInProof_34 : ℕ) (C : ℝ), ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    OrderReductionHypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em →
    ∀ Y : NeZeroMatrixSubringBoxData w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2))
      (fun α => matrixInProof_139 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ subringInProof_5 neZeroSubring em,
    ∀ ζ₁ : ∀ α : σ₀ × Fin (r + 1), NeZeroFamZModCellData w sc q₁ ((logbPrimeSmul r η k₀ α.2).of_applyInProof h η), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ₁ α)) →
      Le zMod_2 (famBox_8 q₁ Y.y) (FamImpl.productSubmodules fun α => (ζ₁ α).toFamImpl)
        ((C * δ₁ + C * em + ResidueFamilyEstimates.oneInProof sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨naturalInProof_34, algebraMapInProof_149⟩ := LeMulInvIffThinTheory.logLeOfApply_3 hH
  refine ⟨naturalInProof_34, 10, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := algebraMapInProof_149 ce hce
  refine ⟨c₁ + 2500, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y hGInProof subringInProof_516
  obtain ⟨hT, hcell⟩ := hc₁ c (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em H
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hLe_50 : (100 : ℝ) ≤ Θ := H.step.ge
  have hpowImpl : Θ ^ 2000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) H.step.pow_le
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hOneStrictBound_2) hpowImpl
  have hT0Impl : (0 : ℝ) ≤ sc.T := by linarith
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := by linarith
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have key : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hT0Impl (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hpowImpl
  have hPowEqBy_494 : Θ ^ 20 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 20 := by positivity
    rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hT0Impl (by norm_num),
      show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hpowImpl
  have hPowBound_3 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by nlinarith) key
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.step.names hPowBound_3
  have hq0Impl : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hCastPosIdentity_4 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have hLeTransIdentity_10 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right hCastPosIdentity_4.le (one_le_pow₀ coefficientNormInProof)) H.hPowLeQ
  have logInProof_150 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.hCardBound hPowBound_3
  have hLogEqLeTrans_4 : Real.log q₁ ≤ Θ := le_trans (Real.log_le_log hCastPosIdentity_4 hLeTransIdentity_10) H.hCardBound
  have hPowEqLeMulOfOneLeRight_5 : (q₁ : ℝ) ≤ q₁ * sc.T ^ 11 := le_mul_of_one_le_right hCastPosIdentity_4.le (one_le_pow₀ coefficientNormInProof)
  have hPowEqLeTrans_99 : (q₁ : ℝ) ≤ q * sc.T ^ 11 := le_trans hLeTransIdentity_10 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ coefficientNormInProof))
  have hh1Impl : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) H.isDedekindDomainNeIsIntegral.hPowLeH
  have hLogBound_37 : Real.log sc.T ≤ Θ :=
    le_trans (Real.log_le_log hLtOfLtOfLeIdentity (le_mul_of_one_le_left hT0Impl hh1Impl)) H.step.hT
  have hY : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := sc.ω.expLeAdd
      rw [h0, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P hP
    have hPY := (sc.existsComputableEffectiveCase P hP).2
    linarith
  have hPowEqBy_461 : sc.T ^ 20 ≤ (q₁ : ℝ) := by
    have a1 : sc.T ^ 20 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
    have a2 : sc.T ^ c ≤ (h * sc.T) ^ c := pow_le_pow_left₀ hT0Impl (le_mul_of_one_le_left hT0Impl hh1Impl) c
    have a3 : (h * sc.T) ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
      le_mul_of_one_le_left (pow_nonneg (mul_nonneg (by linarith) hT0Impl) _) (one_le_pow₀ hY)
    linarith [H.hPowBound_35]
  have cardInProof_125 : sc.T ≤ (⌈sc.T⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by have := Nat.ceil_lt_add_one hT0Impl; linarith
  have hMinInProof_13 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := by linarith
  have hNpos : 0 < ⌈sc.T⌉₊ ^ 10 := pow_pos (Nat.cast_pos.mp hMinInProof_13) 10
  have hLeTransIdentity_148 : (2048 : ℝ) ≤ sc.T := le_trans (by nlinarith) (le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num : 2 ≤ 2000)) hpowImpl)
  have hLogBound_45 : ⌈sc.T⌉₊ ^ 10 ≤ q₁ := by
    have : ((⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ q₁ := by
      push_cast
      calc (⌈sc.T⌉₊ : ℝ) ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ hMinInProof_13.le hN2 10
        _ = 1024 * sc.T ^ 10 := by ring
        _ ≤ sc.T ^ 10 * sc.T ^ 10 := by
          gcongr
          exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hTBound_2 10)
        _ = sc.T ^ 20 := by ring
        _ ≤ q₁ := hPowEqBy_461
    exact_mod_cast this
  have hResDistinct : 1 ≤ q₁ / ⌈sc.T⌉₊ ^ 10 := Nat.div_pos hLogBound_45 hNpos
  haveI : NeZero (q₁ / ⌈sc.T⌉₊ ^ 10) := ⟨by omega⟩
  have hPowIdentity_806 : (1 : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by exact_mod_cast hResDistinct
  have h1Impl : ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 10 ≤ q₁ := by
    have hm : q₁ / ⌈sc.T⌉₊ ^ 10 * ⌈sc.T⌉₊ ^ 10 ≤ q₁ := Nat.div_mul_le_self q₁ _
    calc ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 10 ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 := by
          gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ q₁ := by exact_mod_cast hm
  have h2' : (q₁ : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by
    have hlt := Nat.lt_div_mul_add (a := q₁) hNpos
    have hlt' : (q₁ : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 + (⌈sc.T⌉₊ : ℝ) ^ 10 := by
      have := (Nat.cast_le (α := ℝ)).mpr hlt.le
      push_cast at this
      exact this
    have hCardEqBy_26 : (0 : ℝ) ≤ (⌈sc.T⌉₊ : ℝ) ^ 10 := by positivity
    have hPowEqPowLePowLeft_40 : (⌈sc.T⌉₊ : ℝ) ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ hMinInProof_13.le hN2 10
    have hExpBound_10 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc (q₁ : ℝ) ≤ 2 * ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 := by nlinarith
      _ ≤ 2 * ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (2 * sc.T) ^ 10 := by gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (2048 * sc.T ^ 10) := by ring
      _ ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (sc.T * sc.T ^ 10) := by gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by ring
  have h3Impl : ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 4 ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (by positivity)) h1Impl
  have hLogEqLeTrans_7 : Real.log ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ Θ :=
    le_trans (Real.log_le_log (by linarith) (le_trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ coefficientNormInProof)) h1Impl))
      hLogEqLeTrans_4
  haveI : NeZero (q * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero (NeZero.ne q) hNpos.ne'⟩
  have hQ₂ : (q : ℝ) * sc.T ^ 10 ≤ ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
    push_cast
    gcongr
  have hLogIdentity_22 : Real.log ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hLogBound_38 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ 1 + Θ := by
      calc Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log (2 * sc.T) := Real.log_le_log hMinInProof_13 hN2
        _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 1 + Θ := add_le_add (le_trans Real.log_two_lt_d9.le (by norm_num)) hLogBound_37
    push_cast
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have := H.hCardBound
    push_cast
    nlinarith
  have hPowEqBy_714 : (q₁ : ℝ) ≤ ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by
    refine le_trans hPowEqLeTrans_99 ?_
    gcongr
    exact_mod_cast Nat.le_mul_of_pos_right q hNpos
  set q₁' := q₁ / ⌈sc.T⌉₊ ^ 10 with minInProof_38
  set Q₂ := q * ⌈sc.T⌉₊ ^ 10 with minInProof_23
  have hok : ∀ i : ℕ, (matrixInProof_139 r η k₀ i).SubringLamCondition r k₀ ⌈Real.log 2 / η⌉ :=
    fun i => HjjCompAntitoneTheory.matrixLog_6 r H.hOneLeR H.hValuePos_2 H.hValueNonpos i
  have gMemTop_5 : ∀ (i : ℕ) (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → f 1 ≤ 1 →
      ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ Θ →
      ∃ ζ : NeZeroFamZModCellData w sc Q (fun j μ => f ((matrixInProof_139 r η k₀ i).of_applyInProof h η j μ)), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro i f rEqZero hfm hf1 Q _ hQ logInProof_156
    have := (hcell _ (HjjCompAntitoneTheory.matrixGt_15 (hok i) f rEqZero hfm fun x hx => le_trans (hfm hx) hf1)).1 Q hQ logInProof_156
    rwa [HjjCompAntitoneTheory.matrixEqOfApply_2 _ f rEqZero] at this
  have hMonotone_2 : ∀ (i : ℕ) (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → f 1 ≤ 1 →
      ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.AtTopMeasureCondition sc Q (fun j μ => f ((matrixInProof_139 r η k₀ i).of_applyInProof h η j μ))) := by
    intro i f rEqZero hfm hf1 Q _ hQ logInProof_156
    have := (hcell _ (HjjCompAntitoneTheory.matrixGt_15 (hok i) f rEqZero hfm fun x hx => le_trans (hfm hx) hf1)).2 Q hQ logInProof_156
    rwa [HjjCompAntitoneTheory.matrixEqOfApply_2 _ f rEqZero] at this
  have nn : ∀ {a b : ℝ≥0}, (a : ℝ) ≤ b → a ≤ b := fun h => NNReal.coe_le_coe.mp h
  have iffIdealMemSpanSingleton : Monotone fun x : ℝ≥0 => x := monotone_id
  have iterateAttributeLe : Monotone fun x : ℝ≥0 => 1 / 2 * x := fun a b hab => by dsimp only; gcongr
  have mM : Monotone fun x : ℝ≥0 => min (1 / 2 * x) (1 / 10) := fun a b hab => by dsimp only; gcongr
  have idealMvPowerSeries_4 : Monotone fun x : ℝ≥0 => 1 / 2 * x - 1 / 10 := fun a b hab => by dsimp only; gcongr
  have hMonotoneEqDsimp : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x) := fun a b hab => by dsimp only; gcongr
  have kappa10Impl : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x + min (1 / 2 * x) (1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have hMonotoneIdentity_3 : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x + (1 / 2 * x - 1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have hMonotoneEqDsimp_2 : Monotone fun x : ℝ≥0 => 1 / 2 * (x + 1 / 2 * x) := fun a b hab => by dsimp only; gcongr
  have spanInProof_21 : Monotone fun x : ℝ≥0 => 10 * min (1 / 2 * x) (1 / 10) := fun a b hab => by dsimp only; gcongr
  have hMonotoneIdentity_5 : Monotone fun x : ℝ≥0 => 1 / 2 * (min (1 / 2 * x) (1 / 10) + 10 * min (1 / 2 * x) (1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have bAImpl : (1 / 2 * 1 : ℝ≥0) ≤ 1 := nn (by norm_num)
  have bM : min (1 / 2 * 1 : ℝ≥0) (1 / 10) ≤ 1 := le_trans (min_le_right _ _) (nn (by norm_num))
  have matrixOfApply : (1 / 2 * 1 - 1 / 10 : ℝ≥0) ≤ 1 := le_trans tsub_le_self bAImpl
  have hMulIdentity_124 : (1 / 2 * (1 / 2 * 1) : ℝ≥0) ≤ 1 := nn (by norm_num)
  have kappa6Impl : (1 / 2 * (1 / 2 * 1 + min (1 / 2 * 1) (1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _) (nn (by norm_num : ((1 / 2 * (1 / 2 * 1 + 1 / 10) : ℝ≥0) : ℝ) ≤ 1))
  have hAddIdentity_110 : (1 / 2 * (1 / 2 * 1 + (1 / 2 * 1 - 1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact tsub_le_self) (nn (by norm_num : ((1 / 2 * (1 / 2 * 1 + 1 / 2 * 1) : ℝ≥0) : ℝ) ≤ 1))
  have hAddIdentity_365 : (1 / 2 * (1 + 1 / 2 * 1) : ℝ≥0) ≤ 1 := nn (by norm_num)
  have subInProof_39 : (10 * min (1 / 2 * 1) (1 / 10) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _) (nn (by norm_num : ((10 * (1 / 10) : ℝ≥0) : ℝ) ≤ 1))
  have hMinIdentity_11 : (1 / 2 * (min (1 / 2 * 1) (1 / 10) + 10 * min (1 / 2 * 1) (1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _)
      (nn (by norm_num : ((1 / 2 * (1 / 10 + 10 * (1 / 10)) : ℝ≥0) : ℝ) ≤ 1))
  choose ζ₁ hζ₁ using fun α : σ₀ × Fin (r + 1) =>
    (gMemTop_5 α.2 _ rfl iffIdealMemSpanSingleton (le_refl _) q₁ hPowEqLeMulOfOneLeRight_5 hLogEqLeTrans_4 :
      ∃ ζ : NeZeroFamZModCellData w sc q₁ ((matrixInProof_139 r η k₀ α.2).of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
  choose minInProof_24 hAlgebraMapEqBy_6 using fun α : σ₀ × Fin (r + 1) =>
    (gMemTop_5 α.2 _ (by simp) iterateAttributeLe bAImpl q₁ hPowEqLeMulOfOneLeRight_5 hLogEqLeTrans_4 :
      ∃ ζ : NeZeroFamZModCellData w sc q₁ ((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
  choose minInProof_33 minInProof_40 using fun α : σ₀ × Fin (r + 1) =>
    (gMemTop_5 α.2 _ (by simp) hMonotoneEqDsimp_2 hAddIdentity_365 q₁ hPowEqLeMulOfOneLeRight_5 hLogEqLeTrans_4 :
      ∃ ζ : NeZeroFamZModCellData w sc q₁ ((1 / 2 : ℝ≥0) • ((matrixInProof_139 r η k₀ α.2).of_applyInProof h η +
        (1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η)), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
  choose hMulBoundIdentity_2 hPowIdentity_17 using fun α : σ₀ × Fin (r + 1) =>
    (gMemTop_5 α.2 _ (by simp) mM bM q₁ hPowEqLeMulOfOneLeRight_5 hLogEqLeTrans_4 :
      ∃ ζ : NeZeroFamZModCellData w sc q₁ (fun m μ => min (((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ) (1 / 10 : ℝ≥0)),
        ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
  choose minInProof_28 hSubringIdentity_7 using fun α : σ₀ × Fin (r + 1) =>
    (gMemTop_5 α.2 _ (by simp) idealMvPowerSeries_4 matrixOfApply q₁' h2' hLogEqLeTrans_7 :
      ∃ ζ : NeZeroFamZModCellData w sc q₁' (fun m μ => ((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ - (1 / 10 : ℝ≥0)),
        ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
  choose minInProof_45 minInProof_37 using fun α : σ₀ × Fin (r + 1) =>
    (gMemTop_5 α.2 _ (by simp) idealMvPowerSeries_4 matrixOfApply q₁ hPowEqLeMulOfOneLeRight_5 hLogEqLeTrans_4 :
      ∃ ζ : NeZeroFamZModCellData w sc q₁ (fun m μ => ((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ - (1 / 10 : ℝ≥0)),
        ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
  choose minInProof_39 minInProof_29 using fun α : σ₀ × Fin (r + 1) =>
    (gMemTop_5 α.2 _ (by simp) hMonotoneEqDsimp hMulIdentity_124 q₁ hPowEqLeMulOfOneLeRight_5 hLogEqLeTrans_4 :
      ∃ ζ : NeZeroFamZModCellData w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η)), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
  choose minInProof_44 minInProof_41 using fun α : σ₀ × Fin (r + 1) =>
    (gMemTop_5 α.2 _ (by simp) kappa10Impl kappa6Impl q₁ hPowEqLeMulOfOneLeRight_5 hLogEqLeTrans_4 :
      ∃ ζ : NeZeroFamZModCellData w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η +
        fun m μ => min (((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ) (1 / 10 : ℝ≥0))), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
  choose minInProof_35 minInProof_32 using fun α : σ₀ × Fin (r + 1) =>
    (gMemTop_5 α.2 _ (by simp) hMonotoneIdentity_3 hAddIdentity_110 q₁ hPowEqLeMulOfOneLeRight_5 hLogEqLeTrans_4 :
      ∃ ζ : NeZeroFamZModCellData w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η +
        fun m μ => ((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ - (1 / 10 : ℝ≥0))), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
  choose minInProof_31 minInProof_30 using fun α : σ₀ × Fin (r + 1) =>
    (gMemTop_5 α.2 _ (by simp) hMonotoneIdentity_5 hMinIdentity_11 q₁ hPowEqLeMulOfOneLeRight_5 hLogEqLeTrans_4 :
      ∃ ζ : NeZeroFamZModCellData w sc q₁ ((1 / 2 : ℝ≥0) •
        ((fun m μ => min (((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ) (1 / 10 : ℝ≥0)) +
          (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ) (1 / 10 : ℝ≥0))),
        ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
  have DiffContDiffOnDifferentiableOnData := fun α : σ₀ × Fin (r + 1) =>
    (hMonotone_2 α.2 _ rfl iffIdealMemSpanSingleton (le_refl _) q hPowEqLeTrans_99 logInProof_150 : Nonempty (w.AtTopMeasureCondition sc q ((matrixInProof_139 r η k₀ α.2).of_applyInProof h η)))
  have subalgebraInProof_13 := fun α : σ₀ × Fin (r + 1) =>
    (hMonotone_2 α.2 _ (by simp) iterateAttributeLe bAImpl q hPowEqLeTrans_99 logInProof_150 :
      Nonempty (w.AtTopMeasureCondition sc q ((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η)))
  have hAddIdentity_387 := fun α : σ₀ × Fin (r + 1) =>
    (hMonotone_2 α.2 _ (by simp) hMonotoneEqDsimp_2 hAddIdentity_365 q hPowEqLeTrans_99 logInProof_150 :
      Nonempty (w.AtTopMeasureCondition sc q ((1 / 2 : ℝ≥0) • ((matrixInProof_139 r η k₀ α.2).of_applyInProof h η +
        (1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η))))
  have hAddIdentity_93 := fun α : σ₀ × Fin (r + 1) =>
    (hMonotone_2 α.2 _ (by simp) mM bM q hPowEqLeTrans_99 logInProof_150 :
      Nonempty (w.AtTopMeasureCondition sc q (fun m μ => min (((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ) (1 / 10 : ℝ≥0))))
  have hAddIdentity_407 := fun α : σ₀ × Fin (r + 1) =>
    (hMonotone_2 α.2 _ (by simp) mM bM Q₂ hPowEqBy_714 hLogIdentity_22 :
      Nonempty (w.AtTopMeasureCondition sc Q₂ (fun m μ => min (((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ) (1 / 10 : ℝ≥0))))
  have FS := fun α : σ₀ × Fin (r + 1) =>
    (hMonotone_2 α.2 _ (by simp) idealMvPowerSeries_4 matrixOfApply q hPowEqLeTrans_99 logInProof_150 :
      Nonempty (w.AtTopMeasureCondition sc q (fun m μ => ((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ - (1 / 10 : ℝ≥0))))
  have hAddIdentity_445 := fun α : σ₀ × Fin (r + 1) =>
    (hMonotone_2 α.2 _ (by simp) hMonotoneEqDsimp hMulIdentity_124 q hPowEqLeTrans_99 logInProof_150 :
      Nonempty (w.AtTopMeasureCondition sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η))))
  have hAddIdentity_437 := fun α : σ₀ × Fin (r + 1) =>
    (hMonotone_2 α.2 _ (by simp) kappa10Impl kappa6Impl q hPowEqLeTrans_99 logInProof_150 :
      Nonempty (w.AtTopMeasureCondition sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η +
        fun m μ => min (((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ) (1 / 10 : ℝ≥0)))))
  have hAddIdentity_378 := fun α : σ₀ × Fin (r + 1) =>
    (hMonotone_2 α.2 _ (by simp) hMonotoneIdentity_3 hAddIdentity_110 q hPowEqLeTrans_99 logInProof_150 :
      Nonempty (w.AtTopMeasureCondition sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η +
        fun m μ => ((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ - (1 / 10 : ℝ≥0)))))
  have hAddIdentity_13 := fun α : σ₀ × Fin (r + 1) =>
    (hMonotone_2 α.2 _ (by simp) spanInProof_21 subInProof_39 q hPowEqLeTrans_99 logInProof_150 :
      Nonempty (w.AtTopMeasureCondition sc q ((10 : ℝ≥0) •
        fun m μ => min (((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ) (1 / 10 : ℝ≥0))))
  have hAddIdentity_384 := fun α : σ₀ × Fin (r + 1) =>
    (hMonotone_2 α.2 _ (by simp) hMonotoneIdentity_5 hMinIdentity_11 q hPowEqLeTrans_99 logInProof_150 :
      Nonempty (w.AtTopMeasureCondition sc q ((1 / 2 : ℝ≥0) •
        ((fun m μ => min (((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ) (1 / 10 : ℝ≥0)) +
          (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ) (1 / 10 : ℝ≥0)))))
  have L1 := Y.upper ζ₁ hζ₁
  have hFamGt : Le zMod_2 Y.y (FamImpl.smul (1 / 2) (FamImpl.productSubmodules fun α => (ζ₁ α).toFamImpl))
      (δ₁ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) :=
    ⟨L1.1, fun A X modInProof => by simpa only [HjjCompAntitoneTheory.famIdentity_10] using L1.2 A X modInProof⟩
  have N2 := HjjCompAntitoneTheory.famGtCard_2 (1 / 2) (F := fun α => (ζ₁ α).toFamImpl) (G := fun α => (minInProof_24 α).toFamImpl)
    (fun α => ResidueFamilyEstimates.famSmul (1 / 2) (Q := q) H.hPowLeQ logInProof_150 hT (DiffContDiffOnDifferentiableOnData α).some (subalgebraInProof_13 α).some (hAddIdentity_387 α).some (minInProof_40 α)
      (hζ₁ α) (hAlgebraMapEqBy_6 α))
  have L2 := actInProof_2 hFamGt N2
  have SubmoduleFinrankCondition := ResidueFamilyEstimates.powNonnegAct (q' := fun _ => q₁) (q₁ := fun _ => q₁) (q₁' := fun _ => q₁') (1 / 10) Y.y
    (FamImpl.productSubmodules fun α => (minInProof_24 α).toFamImpl) L2 Y.mod hT hσ (fun _ => H.hPowLeQ) (fun _ => h1Impl) (fun _ => h1Impl)
  have hValuePos_26 : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have : (sc.T)⁻¹ ≤ (1 / 10 : ℝ) := by
      rw [inv_le_comm₀ hLtOfLtOfLeIdentity (by norm_num)]
      norm_num
      linarith
    exact_mod_cast this
  have hOneLeExp : (1 / 10 : ℝ≥0) ≤ 1 := nn (by norm_num)
  have AlgebraicNumbersIsCMCondition_2 := ResidueFamilyEstimates.neZeroCard (q := fun _ : σ₀ × Fin (r + 1) => q₁) (q' := fun _ => q₁') (Q := fun _ => q)
    (a := fun α => (1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) (θ := 1 / 10) hValuePos_26 hOneLeExp hT hσ
    minInProof_24 hMulBoundIdentity_2 minInProof_28 minInProof_45 hAlgebraMapEqBy_6 hPowIdentity_17 hSubringIdentity_7 minInProof_37 minInProof_39 minInProof_44 minInProof_35 minInProof_29 minInProof_41 minInProof_32 (fun _ => h3Impl) (fun _ => H.hPowLeQ)
    (fun _ => logInProof_150) (fun α => ⟨subalgebraInProof_13 α, hAddIdentity_93 α, FS α⟩) (fun α => ⟨hAddIdentity_445 α, hAddIdentity_437 α, hAddIdentity_378 α⟩) (fun _ => Q₂)
    (fun _ => hQ₂) (fun _ => hLogIdentity_22) hAddIdentity_407
  have ModelSequenceOfBlowupsCondition := actInProof_2 SubmoduleFinrankCondition AlgebraicNumbersIsCMCondition_2
  have LieSubmoduleCondition := actSmul ModelSequenceOfBlowupsCondition 10
  have evalMemMul : ∀ α : σ₀ × Fin (r + 1), (logbPrimeSmul r η k₀ α.2).of_applyInProof h η =
      (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (matrixInProof_139 r η k₀ α.2).of_applyInProof h η) m μ) (1 / 10 : ℝ≥0) := by
    intro α
    rw [minUnfoldEq r H.hOneLeR η k₀ α.2]
    exact HjjCompAntitoneTheory.matrixEqOfApply_2 _ (fun x => 10 * min (1 / 2 * x) (1 / 10)) (by simp) h η
  have hMinInProof := HjjCompAntitoneTheory.famGtCard_2 (10 : ℝ≥0) (F := fun α => (hMulBoundIdentity_2 α).toFamImpl)
    (G := fun α => (HjjCompAntitoneTheory.artinLSeries_53 (evalMemMul α) (hGInProof α)).toFamImpl)
    (fun α => ResidueFamilyEstimates.famSmul 10 (Q := q) H.hPowLeQ logInProof_150 hT (hAddIdentity_93 α).some (hAddIdentity_13 α).some (hAddIdentity_384 α).some (minInProof_30 α) (hPowIdentity_17 α)
      (HjjCompAntitoneTheory.artinLSeries_58 (evalMemMul α) (subringInProof_516 α)))
  have IsSymmMatrixCondition := actInProof_2 LieSubmoduleCondition hMinInProof
  have hpi : (FamImpl.productSubmodules fun α => (HjjCompAntitoneTheory.artinLSeries_53 (evalMemMul α) (hGInProof α)).toFamImpl) = FamImpl.productSubmodules fun α => (hGInProof α).toFamImpl :=
    congrArg FamImpl.productSubmodules (funext fun α => HjjCompAntitoneTheory.artinLSeriesIdentity_3 (evalMemMul α) (hGInProof α))
  rw [hpi] at IsSymmMatrixCondition
  refine actInProof IsSymmMatrixCondition ?_
  haveI : Nonempty (σ₀ × Fin (r + 1)) := by
    haveI := H.nonempty
    infer_instance
  have hs : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have hRpowNonnegIdentity_3 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 2 := Real.rpow_nonneg hT0Impl _
  have hRpowNonnegIdentity_8 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 3 := Real.rpow_nonneg hT0Impl _
  have hRpowLeRpowOfExponentLeIdentity_2 : ResidueFamilyEstimates.oneInProof sc 2 ≤ ResidueFamilyEstimates.oneInProof sc 3 := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hPowEqLeTrans_2 : (1000 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 27 - (1 / 3) ^ 9) := by
    have a1 : Θ ^ 2 ≤ Θ ^ 20 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
    have a2 : (1000 : ℝ) ≤ Θ ^ 20 := by nlinarith
    exact le_trans a2 (le_trans hPowEqBy_494 (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)))
  have hErrBound : 1000 * ResidueFamilyEstimates.oneInProof sc 3 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    unfold ResidueFamilyEstimates.oneInProof
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 9)) = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) * sc.T ^ ((1 : ℝ) / 27 - (1 / 3) ^ 9) := by
      rw [← Real.rpow_add hLtOfLtOfLeIdentity]
      norm_num
    rw [hsplit, mul_comm (1000 : ℝ)]
    exact mul_le_mul_of_nonneg_left hPowEqLeTrans_2 (Real.rpow_nonneg hT0Impl _)
  have hRangeEqSumNonneg_2 : 0 ≤ subringInProof_5 := by rw [H.hSubringEqPow]; exact Real.rpow_nonneg hT0Impl _
  have hSm2 : subringInProof_5 ≤ sc.T ^ 2 := by
    rw [H.hSubringEqPow]
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
      _ ≤ sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hValueNonneg_22 : toFunToLex ((sc.T ^ 9)⁻¹) subringInProof_5 ≤ 2 * (sc.T ^ 2)⁻¹ :=
    BoxBijectiveTheory.powBoundInProof_416 hTBound_2 (by positivity) le_rfl hRangeEqSumNonneg_2 hSm2
  have hLogEqSqrtNonneg : 0 ≤ toFunToLex ((sc.T ^ 9)⁻¹) subringInProof_5 := Real.sqrt_nonneg _
  have hPowBound_91 : neZeroSubring ≤ sc.T := by
    refine le_trans H.hPowBound_34 ?_
    calc sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hByIdentity_29 : sc.T⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hκ : neZeroSubring * toFunToLex ((sc.T ^ 9)⁻¹) subringInProof_5 ≤ 2 * ResidueFamilyEstimates.oneInProof sc 3 := by
    calc neZeroSubring * toFunToLex ((sc.T ^ 9)⁻¹) subringInProof_5 ≤ sc.T * (2 * (sc.T ^ 2)⁻¹) := mul_le_mul hPowBound_91 hValueNonneg_22 hLogEqSqrtNonneg hT0Impl
      _ = 2 * sc.T⁻¹ := by field_simp
      _ ≤ 2 * ResidueFamilyEstimates.oneInProof sc 3 := by linarith
  rw [HjjCompAntitoneTheory.sqrtIdentity_3 (by positivity), HjjCompAntitoneTheory.sqrtIdentity_3 (by positivity)]
  set s := Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))
  have f1 : em ≤ em * s := le_mul_of_one_le_right H.hEmNonneg hs
  have f2 : ResidueFamilyEstimates.oneInProof sc 3 ≤ ResidueFamilyEstimates.oneInProof sc 3 * s := le_mul_of_one_le_right hRpowNonnegIdentity_8 hs
  have f3Impl : ResidueFamilyEstimates.oneInProof sc 2 * s ≤ ResidueFamilyEstimates.oneInProof sc 3 * s := mul_le_mul_of_nonneg_right hRpowLeRpowOfExponentLeIdentity_2 (by linarith)
  have f4 : 1000 * ResidueFamilyEstimates.oneInProof sc 3 * s ≤ ResidueFamilyEstimates.oneInProof sc 9 * s := mul_le_mul_of_nonneg_right hErrBound (by linarith)
  have f5 : 0 ≤ δ₁ * s := mul_nonneg H.hValueNonneg_10 (by linarith)
  push_cast
  nlinarith
end ArtinLSeries.RampProfiles.PowLeNamesTheory_2
