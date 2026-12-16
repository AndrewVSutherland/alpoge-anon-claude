module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses2
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition
public import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory_2.LeMulInvIffThinTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

theorem logLeOfApply_3 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    OrderReductionHypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em →
    ResidueFamilyEstimates.TendstoNhdsCondition sc ∧ ∀ P : MatrixInProof, P.SubringLamCondition r k₀ ⌈Real.log 2 / η⌉ →
      (∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ Θ →
        ∃ ζ : NeZeroFamZModCellData w sc Q (P.of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) ∧
      (∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.AtTopMeasureCondition sc Q (P.of_applyInProof h η))) := by
  refine ⟨20, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hH ce
  refine ⟨max (cF + 11) 2500, fun c hc => ?_⟩
  have hcF : cF + 11 ≤ c := le_trans (le_max_left _ _) hc
  have hLeTransIdentity_179 : 2500 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η β m r σ₀ _ g q q₁ k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em hY
  have hS := hY.isDedekindDomainNeIsIntegral
  have hSt := hY.step
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hS.hPowLeH
  have listHeightLog : (0 : ℝ) < h := by linarith
  have hhT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hValueNonneg_21 := hSt.subringMembershipIdentity
  have hLe_71 := hSt.arithmeticPos
  have hLe_62 : η ≤ 1 / 50 := hLe_71.trans (by norm_num)
  have hLe_50 := hSt.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowLeT : Θ ^ c ≤ sc.T := hSt.pow_le
  have hTBound_3 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowLeT
  have hPowBound_3 : Θ ≤ sc.T / 4 := by
    have h1 : 4 * Θ ≤ Θ ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hPowEqBy_12 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ (1000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowLeT
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num] at h2 ⊢
    rwa [Real.pow_rpow_inv_natCast (by linarith) (by norm_num)] at h2
  have hTr : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
  have hk₀ : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hY.hValueNonpos
  have hexpImpl := hY.expBound_4
  have hlk : -((k₀ : ℝ) * η) ≤ Real.log Θ := by
    rw [← Real.log_exp (-((k₀ : ℝ) * η))]
    exact Real.log_le_log (Real.exp_pos _) hexpImpl
  have hw0 : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hValueNonneg_21)
  set K : ℕ := (⌈Real.log 2 / η⌉ - k₀).toNat with hLogIdentity_4
  have hSubgroupBound : (K : ℤ) = ⌈Real.log 2 / η⌉ - k₀ := Int.toNat_of_nonneg (by have := hY.hValueNonpos; omega)
  have hMulDistinct_2 : (K : ℝ) = ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) - k₀ := by
    have h1 : ((K : ℤ) : ℝ) = ((⌈Real.log 2 / η⌉ - k₀ : ℤ) : ℝ) := by rw [hSubgroupBound]
    push_cast at h1
    exact h1
  have hceil : ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
  have expInProof_150 : (K : ℝ) * η ≤ Real.log 2 + η + Real.log Θ := by
    have h1 : (K : ℝ) * η < (Real.log 2 / η + 1) * η - k₀ * η := by
      rw [hMulDistinct_2, sub_mul]; linarith [mul_lt_mul_of_pos_right hceil hValueNonneg_21]
    have h2 : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith
  have hExpEqExpLeExp_5 : Real.exp η * (1 - η) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 := Real.exp_pos η
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have hExpEqBy_10 : Real.exp η ≤ 1.0002 := by
    have h1 : (0 : ℝ) < 1 - η := by linarith
    have h2 : Real.exp η ≤ 1 / (1 - η) := by rw [le_div_iff₀ h1]; exact hExpEqExpLeExp_5
    have h3 : 1 / (1 - η) ≤ 1.0002 := by rw [div_le_iff₀ h1]; linarith
    exact h2.trans h3
  have hExpEqExpLeExp : Real.exp ((K : ℝ) * η) ≤ 3 * Θ := by
    calc Real.exp ((K : ℝ) * η) ≤ Real.exp (Real.log 2 + η + Real.log Θ) := Real.exp_le_exp.mpr expInProof_150
      _ = 2 * Real.exp η * Θ := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by linarith)]
      _ ≤ 3 * Θ := by
          have := mul_le_mul_of_nonneg_right hExpEqBy_10 (by linarith : (0 : ℝ) ≤ Θ)
          linarith
  have hLogBound_55 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hPowBound_98 : η⁻¹ ≤ Θ := hSt.eta
  have hl2Impl : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have hOneLeMul_2 : (K : ℝ) ≤ sc.T := by
    have hmkImpl : -(k₀ : ℝ) ≤ Real.log Θ * η⁻¹ := by
      rw [le_mul_inv_iff₀ hValueNonneg_21]; linarith
    have h1 : (K : ℝ) < Real.log 2 * η⁻¹ + 1 + Real.log Θ * η⁻¹ := by
      rw [hMulDistinct_2]; linarith [div_eq_mul_inv (Real.log 2) η]
    have h2 : Real.log 2 * η⁻¹ ≤ 0.7 * Θ := mul_le_mul hl2Impl hPowBound_98 (inv_nonneg.mpr hValueNonneg_21.le) (by norm_num)
    have h3 : Real.log Θ * η⁻¹ ≤ (Θ - 1) * Θ := mul_le_mul hLogBound_55 hPowBound_98 (inv_nonneg.mpr hValueNonneg_21.le) (by linarith)
    linarith
  have filterInProof_54 : 0 < h * Real.exp ((k₀ : ℝ) * η) := mul_pos listHeightLog (Real.exp_pos _)
  let grImpl : TendstoFinsetSumCondition := ⟨h * Real.exp ((k₀ : ℝ) * η), η, K, filterInProof_54, hValueNonneg_21, hLe_62⟩
  have formHeightInProof_10 : grImpl.β ≤ h := by
    have h1 : Real.exp ((k₀ : ℝ) * η) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_le_mul_of_nonneg_right hk₀ hValueNonneg_21.le
      simpa using this)
    show h * Real.exp ((k₀ : ℝ) * η) ≤ h
    exact mul_le_of_le_one_right listHeightLog.le h1
  have hMulEqBy_50 : h ≤ grImpl.β * Θ := by
    have h1 : Real.exp ((k₀ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) = 1 := by rw [← Real.exp_add]; simp
    have h2 : h = h * Real.exp ((k₀ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) := by rw [mul_assoc, h1, mul_one]
    show h ≤ h * Real.exp ((k₀ : ℝ) * η) * Θ
    calc h = _ := h2
      _ ≤ h * Real.exp ((k₀ : ℝ) * η) * Θ := mul_le_mul_of_nonneg_left hexpImpl filterInProof_54.le
  have hBaseIdentity_4 : h ≤ grImpl.β * sc.T := hMulEqBy_50.trans (mul_le_mul_of_nonneg_left (by linarith) filterInProof_54.le)
  have hPowBound_72 : sc.T ^ cF ≤ grImpl.β := by
    have h1 : sc.T ^ cF * sc.T ≤ sc.T ^ c := by rw [← pow_succ]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
    have h2 : sc.T ^ cF * sc.T ≤ grImpl.β * sc.T := (h1.trans hS.hPowLeH).trans hBaseIdentity_4
    exact le_of_mul_le_mul_right h2 hT0Impl
  have hMulEqOneLeMulOfOneLeOfOneLe_21 : (1 : ℝ) ≤ grImpl.β * sc.T := one_le_mul_of_one_le_of_one_le ((one_le_pow₀ coefficientNormInProof).trans hPowBound_72) coefficientNormInProof
  have hMulEqMulLeMulOfNonnegRight_17 : grImpl.β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right formHeightInProof_10 hT0Impl.le
  have hpowImpl : ∀ n : ℕ, n ≤ c → (grImpl.β * sc.T) ^ n ≤ (h * sc.T) ^ c := fun n hn =>
    (pow_le_pow_left₀ (by linarith) hMulEqMulLeMulOfNonnegRight_17 n).trans (pow_le_pow_right₀ hhT hn)
  have hW : SubringOrderExponentTestData cF sc grImpl sc.T := by
    refine ⟨hOneLeMul_2, hExpEqExpLeExp.trans (by linarith), hPowBound_72, (hpowImpl cF (by omega)).trans hS.mulBoundInProof_2,
      (hpowImpl cF (by omega)).trans hS.hPowBound, hS.realInProof_7, ?_, hS.powBoundInProof_17⟩
    intro P hP
    obtain ⟨h1, h2⟩ := hS.thin P hP
    refine ⟨h1, h2.trans ?_⟩
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hG : (grImpl.β * sc.T) ^ cF ≤ sc.G := (hpowImpl cF (by omega)).trans hS.hPowBound_5
  have hτ : grImpl.β⁻¹ ≤ sc.τ := by
    have h1 : h * sc.T⁻¹ ≤ grImpl.β := by rw [← div_eq_mul_inv, div_le_iff₀ hT0Impl]; exact hBaseIdentity_4
    have h2 := inv_anti₀ (by positivity) h1
    exact (h2.trans (le_of_eq (by rw [mul_inv, inv_inv, mul_comm]))).trans hS.hMulBound_3
  have hrn : r ≤ sc.n := by exact_mod_cast hY.r_le
  have sinInProof_4 : ∀ P : MatrixInProof, P.SubringLamCondition r k₀ ⌈Real.log 2 / η⌉ → ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 →
      Real.log Q ≤ sc.T → Nonempty (w.AtTopMeasureCondition sc Q (P.of_applyInProof h η)) := by
    intro P hP Q _ hQ logInProof_156
    have hShiftEqBy : (P.shift (-k₀)).SubringLamCondition r 0 (⌈Real.log 2 / η⌉ - k₀) := by
      refine ⟨fun k => hP.1 (k - -k₀), fun j k => hP.2.1 j (k - -k₀), fun j k hj => hP.2.2.1 j (k - -k₀) hj,
        fun j k hNeInProof => ?_⟩
      obtain ⟨a, b⟩ := hP.2.2.2 j (k - -k₀) hNeInProof
      constructor <;> omega
    have hst : (P.shift (-k₀)).of_applyInProof (h * Real.exp ((k₀ : ℝ) * η)) η = P.of_applyInProof h η := by
      rw [← MatrixInProof.ofApplyEqShift P filterInProof_54 hValueNonneg_21 (-k₀)]
      congr 1
      rw [mul_assoc, ← Real.exp_add, show (k₀ : ℝ) * η + ((-k₀ : ℤ) : ℝ) * η = 0 by push_cast; ring,
        Real.exp_zero, mul_one]
    have hon : grImpl.LamCondition (P.of_applyInProof h η) := by
      have h1 := MatrixInProof.ofApply_2 hShiftEqBy grImpl le_rfl (show ⌈Real.log 2 / η⌉ - k₀ ≤ ((K : ℕ) : ℤ) from hSubgroupBound.ge)
      rwa [show grImpl.β = h * Real.exp ((k₀ : ℝ) * η) from rfl, show grImpl.η = η from rfl, hst] at h1
    have hLogIdentity_154 : P.SubringLamCondition sc.n k₀ ⌈Real.log 2 / η⌉ :=
      ⟨hP.1, hP.2.1, fun j k hj => hP.2.2.1 j k (hrn.trans hj), hP.2.2.2⟩
    have hle1 : ∀ j μ, P.of_applyInProof h η j μ ≤ 1 := by
      intro j μ; unfold MatrixInProof.of_applyInProof; split_ifs
      · exact hP.2.1 _ _
      · exact zero_le_one
    have hY0Impl : 0 ≤ sc.Y ^ sc.n := pow_nonneg (by linarith [sc.logLe]) _
    have hCardIdentity_5 : sc.Y ^ sc.n * (grImpl.β * sc.T) ^ cF ≤ Q := by
      have h1 : (grImpl.β * sc.T) ^ cF * sc.T ^ 11 ≤ (h * sc.T) ^ c := by
        calc (grImpl.β * sc.T) ^ cF * sc.T ^ 11 ≤ (h * sc.T) ^ cF * (h * sc.T) ^ 11 :=
              mul_le_mul (pow_le_pow_left₀ (by linarith) hMulEqMulLeMulOfNonnegRight_17 _) (pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hh1Impl) _)
                (by positivity) (by positivity)
          _ = (h * sc.T) ^ (cF + 11) := by rw [pow_add]
          _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hhT hcF
      have h2 : sc.Y ^ sc.n * (grImpl.β * sc.T) ^ cF * sc.T ^ 11 ≤ Q * sc.T ^ 11 := by
        calc _ = sc.Y ^ sc.n * ((grImpl.β * sc.T) ^ cF * sc.T ^ 11) := by ring
          _ ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := mul_le_mul_of_nonneg_left     h1 hY0Impl
          _ ≤ q₁ := hY.hPowBound_35
          _ ≤ Q * sc.T ^ 11 := hQ
      exact le_of_mul_le_mul_right h2 (by positivity)
    exact hF w sc grImpl hW hG hS.fderivEqElim hτ (P.of_applyInProof h η) Q (MatrixInProof.measurableConditionOfApply hLogIdentity_154 h η) hon hle1 hCardIdentity_5 logInProof_156
  have hByIdentity : ResidueFamilyEstimates.TendstoNhdsCondition sc := by
    refine ⟨?_, hSt.oneLeMulOfOneLeOfOneLe.trans hPowEqBy_12, ?_⟩
    · have h0 : (10 : ℝ) ^ 2 ≤ Θ := by norm_num; linarith
      calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := (pow_mul (10 : ℝ) 2 2500 :)
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) h0 2500
        _ ≤ Θ ^ c := pow_le_pow_right₀ hOneStrictBound_2 hLeTransIdentity_179
        _ ≤ sc.T := hPowLeT
    · rw [hS.fderivEqElim, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT0Impl.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hce)
  refine ⟨hByIdentity, fun P hP => ⟨fun Q _ hQ logInProof_156 => ?_, fun Q _ hQ logInProof_156 => sinInProof_4 P hP Q hQ (logInProof_156.trans hTr)⟩⟩
  obtain ⟨J⟩ := sinInProof_4 P hP Q hQ (logInProof_156.trans (hPowBound_3.trans (by linarith)))
  obtain ⟨ζ, -, hζ⟩ := ArtinLSeries.ResidueFamilyEstimates.existsOneDivInvAnti hByIdentity (logInProof_156.trans hPowEqBy_12) J
  exact ⟨ζ, hζ⟩

end ArtinLSeries.RampProfiles.PowLeNamesTheory_2.LeMulInvIffThinTheory
