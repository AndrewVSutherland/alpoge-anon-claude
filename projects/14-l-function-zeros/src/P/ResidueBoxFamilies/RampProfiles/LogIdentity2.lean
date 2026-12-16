module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeRpowNatCastTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.Filter ArtinLSeries.CoefficientNets

open Classical

theorem logIdentity_113 (c₀ c : ℕ) : ∃ c' : ℕ, ∀ c'' : ℕ, c' ≤ c'' → ∀ ce : ℕ, c₀ ≤ ce → 20 ≤ ce →
    ∀ (B x Θ : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h η ε₁ : ℝ) (M : ℕ), RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c'' B x sc h → PowLeNamesEtaBoxData c'' Θ sc h η M →
    0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    ResidueFamilyEstimates.TendstoNhdsCondition sc ∧ ∃ g : TendstoFinsetSumCondition, g.η = η ∧ g.K = ⌈Real.log ε₁⁻¹ / η⌉₊ + ⌈Real.log 2 / η⌉₊ ∧
      g.β * Real.exp ((⌈Real.log ε₁⁻¹ / η⌉₊ : ℝ) * η) = h ∧ ParWidthFactorialBoundTestData c₀ sc g ∧ SubringOrderExponentTestData c sc g sc.T ∧
      (g.β * sc.T) ^ c ≤ sc.G ∧ sc.G ^ c ≤ sc.ω.Λ := by
  refine ⟨max (max c₀ c + 1) 2500, ?_⟩
  intro c'' hcImpl ce hCeNonneg hLeTransIdentity_26 B x Θ sc h η ε₁ M hS hSt hε0 hSubMemPow hLe_78
  have hc1 : max c₀ c + 1 ≤ c'' := le_trans (le_max_left _ _) hcImpl
  have hc2Impl : 2500 ≤ c'' := le_trans (le_max_right _ _) hcImpl
  have hc0 : c₀ + 1 ≤ c'' := le_trans (Nat.add_le_add_right (le_max_left c₀ c) 1) hc1
  have hcc : c + 1 ≤ c'' := le_trans (Nat.add_le_add_right (le_max_right c₀ c) 1) hc1
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hLeTransIdentity_9 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := by linarith
  have hPowIdentity_43 : ∀ k, k ≤ c'' → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ hOneStrictBound_2 hk).trans hSt.pow_le
  have hTBound_3 : 8 * Θ ≤ sc.T := by
    have := hPowIdentity_43 2 (by omega)
    nlinarith
  have hPowEqLeTrans : Θ ^ 2 + Θ + 2 ≤ sc.T := by
    have := hPowIdentity_43 3 (by omega)
    nlinarith [sq_nonneg Θ, mul_le_mul_of_nonneg_left hΘ (sq_nonneg Θ)]
  have hScEqHT_2 : (1 : ℝ) ≤ sc.T ^ c'' := one_le_pow₀ coefficientNormInProof
  have hh : sc.T ^ c'' ≤ h := hS.hPowLeH
  have hh1Impl : (1 : ℝ) ≤ h := hScEqHT_2.trans hh
  have hLtOfLtOfLeIdentity_3 : (0 : ℝ) < h := by linarith
  have hη := hSt.subringMembershipIdentity
  have hPowBound_98 := hSt.eta
  have hln2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hLogEqLogPos_12 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogEqBy_266 : η ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    have := hSt.arithmeticPos
    norm_num at *
    linarith
  have hExpEqBy_10 : Real.exp η ≤ 2 := by
    calc Real.exp η ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hLogEqBy_266
      _ = 2 := Real.exp_log (by norm_num)
  have subfieldIdentity_2 : ResidueFamilyEstimates.TendstoNhdsCondition sc := by
    unfold ResidueFamilyEstimates.TendstoNhdsCondition
    refine ⟨?_, ?_, ?_⟩
    · have e0 : (10 : ℝ) ^ 5000 = (10 ^ 2) ^ 2500 := pow_mul 10 2 2500
      have e1 : (10 : ℝ) ^ 2 = 100 := by norm_num
      rw [e0, e1]
      exact (pow_le_pow_left₀ (by norm_num) hΘ 2500).trans (hPowIdentity_43 _ hc2Impl)
    · have h1 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hSt.oneLeMulOfOneLeOfOneLe
      have h2 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
        have h3 : Θ ^ (1000 : ℕ) ≤ sc.T := hPowIdentity_43 1000 (by omega)
        calc Θ = (Θ ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4]
              norm_num
          _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
      linarith
    · have e1 : sc.T ^ (-20 : ℝ) = (sc.T ^ (20 : ℕ))⁻¹ := by
        rw [Real.rpow_neg hLtOfLtOfLeIdentity.le]
        norm_cast
      rw [e1, hS.fderivEqElim]
      exact inv_anti₀ (pow_pos hLtOfLtOfLeIdentity _) (pow_le_pow_right₀ coefficientNormInProof hLeTransIdentity_26)
  have h10Impl : (10 : ℝ) ≤ ε₁⁻¹ := by
    rw [← one_div, le_div_iff₀ hε0]
    linarith
  have hDivPosIdentity_2 : 0 < ε₁⁻¹ := inv_pos.mpr hε0
  have hLogEqLogNonneg_81 : 0 ≤ Real.log ε₁⁻¹ := Real.log_nonneg (by linarith)
  have hLogIdentity_125 : Real.log ε₁⁻¹ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos hDivPosIdentity_2
    linarith
  set kl := ⌈Real.log ε₁⁻¹ / η⌉₊ with existsDenCast
  set hMap := ⌈Real.log 2 / η⌉₊ with hLogIdentity_7
  have hLogEqCeilLtAddOne_3 : (kl : ℝ) < Real.log ε₁⁻¹ / η + 1 := Nat.ceil_lt_add_one (div_nonneg hLogEqLogNonneg_81 hη.le)
  have hLogEqCeilLtAddOne_5 : (hMap : ℝ) < Real.log 2 / η + 1 := Nat.ceil_lt_add_one (div_nonneg hLogEqLogPos_12.le hη.le)
  have hMulEqMulNonneg_89 : 0 ≤ (kl : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hLogEqBy_137 : (kl : ℝ) * η ≤ Real.log ε₁⁻¹ + η := by
    have := mul_lt_mul_of_pos_right hLogEqCeilLtAddOne_3 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have hLogEqBy_69 : (hMap : ℝ) * η ≤ Real.log 2 + η := by
    have := mul_lt_mul_of_pos_right hLogEqCeilLtAddOne_5 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have hExpEqBy_89 : Real.exp ((kl : ℝ) * η) ≤ 2 * Θ := by
    calc Real.exp ((kl : ℝ) * η) ≤ Real.exp (Real.log ε₁⁻¹ + η) := Real.exp_le_exp.mpr hLogEqBy_137
      _ = ε₁⁻¹ * Real.exp η := by rw [Real.exp_add, Real.exp_log hDivPosIdentity_2]
      _ ≤ Θ * 2 := mul_le_mul hLe_78 hExpEqBy_10 (Real.exp_pos _).le hFrameIdentity_4
      _ = 2 * Θ := mul_comm _ _
  have hExpEqBy_76 : Real.exp ((hMap : ℝ) * η) ≤ 4 := by
    calc Real.exp ((hMap : ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr hLogEqBy_69
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 4 := by linarith
  have hOneLeMul_2 : ((kl + hMap : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    have a1 : Real.log ε₁⁻¹ / η ≤ Θ * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hLogIdentity_125 hPowBound_98 (inv_nonneg.mpr hη.le) hFrameIdentity_4
    have a2 : Real.log 2 / η ≤ Θ := by
      rw [div_eq_mul_inv]
      calc Real.log 2 * η⁻¹ ≤ 1 * Θ := mul_le_mul hln2.le hPowBound_98 (inv_nonneg.mpr hη.le) zero_le_one
        _ = Θ := one_mul _
    nlinarith
  have expInProof_150 : Real.exp (((kl + hMap : ℕ) : ℝ) * η) ≤ sc.T := by
    push_cast
    rw [add_mul, Real.exp_add]
    calc Real.exp ((kl : ℝ) * η) * Real.exp ((hMap : ℝ) * η) ≤ (2 * Θ) * 4 :=
          mul_le_mul hExpEqBy_89 hExpEqBy_76 (Real.exp_pos _).le (by linarith)
      _ ≤ sc.T := by linarith
  have effectiveForm_25 : h * Real.exp (-((kl : ℝ) * η)) * Real.exp ((kl : ℝ) * η) = h := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have formHeightInProof_10 : h * Real.exp (-((kl : ℝ) * η)) ≤ h :=
    mul_le_of_le_one_right hLtOfLtOfLeIdentity_3.le (Real.exp_le_one_iff.mpr (by linarith))
  have filterInProof_54 : 0 < h * Real.exp (-((kl : ℝ) * η)) := mul_pos hLtOfLtOfLeIdentity_3 (Real.exp_pos _)
  have hhT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  obtain ⟨g, hHIdentity, hEqInProof_45, hToNatIdentity⟩ : ∃ g : TendstoFinsetSumCondition, g.β = h * Real.exp (-((kl : ℝ) * η)) ∧ g.η = η ∧ g.K = kl + hMap :=
    ⟨⟨h * Real.exp (-((kl : ℝ) * η)), η, kl + hMap, filterInProof_54, hη, by linarith [hSt.arithmeticPos]⟩, rfl, rfl, rfl⟩
  have logInProof_149 : g.β * sc.T ≤ h * sc.T := by
    rw [hHIdentity]
    exact mul_le_mul_of_nonneg_right formHeightInProof_10 hLtOfLtOfLeIdentity.le
  have hPowEqPowPos_3 : 0 ≤ g.β * sc.T := by
    rw [hHIdentity]
    exact mul_nonneg filterInProof_54.le hLtOfLtOfLeIdentity.le
  have hByIdentity_470 : ∀ a : ℕ, a + 1 ≤ c'' → SubringOrderExponentTestData a sc g sc.T := by
    intro a ha
    unfold SubringOrderExponentTestData
    refine ⟨?_, ?_, ?_, ?_, ?_, hS.realInProof_7, ?_, hS.powBoundInProof_17⟩
    · rw [hToNatIdentity]
      exact hOneLeMul_2
    · rw [hToNatIdentity, hEqInProof_45]
      exact expInProof_150
    · have e1 : sc.T ^ a * sc.T ≤ h := by
        rw [← pow_succ]
        exact (pow_le_pow_right₀ coefficientNormInProof ha).trans hh
      have e2 : sc.T ^ a * Real.exp ((kl : ℝ) * η) ≤ g.β * Real.exp ((kl : ℝ) * η) := by
        rw [hHIdentity, effectiveForm_25]
        calc sc.T ^ a * Real.exp ((kl : ℝ) * η) ≤ sc.T ^ a * sc.T :=
              mul_le_mul_of_nonneg_left (hExpEqBy_89.trans (by linarith)) (pow_pos hLtOfLtOfLeIdentity a).le
          _ ≤ h := e1
      exact le_of_mul_le_mul_right e2 (Real.exp_pos _)
    · exact (pow_le_pow_left₀ hPowEqPowPos_3 logInProof_149 a).trans ((pow_le_pow_right₀ hhT (by omega)).trans hS.mulBoundInProof_2)
    · exact (pow_le_pow_left₀ hPowEqPowPos_3 logInProof_149 a).trans ((pow_le_pow_right₀ hhT (by omega)).trans hS.hPowBound)
    · intro P hP
      obtain ⟨p1, p2⟩ := hS.thin P hP
      refine ⟨p1, p2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
      have : (sc.T ^ c'')⁻¹ ≤ (sc.T ^ a)⁻¹ :=
        inv_anti₀ (pow_pos hLtOfLtOfLeIdentity _) (pow_le_pow_right₀ coefficientNormInProof (by omega))
      linarith
  refine ⟨subfieldIdentity_2, g, hEqInProof_45, hToNatIdentity, ?_, ?_, hByIdentity_470 c hcc, ?_, ?_⟩
  · rw [hHIdentity]
    exact effectiveForm_25
  · unfold ParWidthFactorialBoundTestData
    refine ⟨⟨?_, ?_⟩, hByIdentity_470 c₀ hc0⟩
    · rw [hS.fderivEqElim]
      exact inv_anti₀ (pow_pos hLtOfLtOfLeIdentity _) (pow_le_pow_right₀ coefficientNormInProof hCeNonneg)
    · rw [hHIdentity, mul_inv, Real.exp_neg, inv_inv]
      calc h⁻¹ * Real.exp ((kl : ℝ) * η) ≤ h⁻¹ * sc.T :=
            mul_le_mul_of_nonneg_left (hExpEqBy_89.trans (by linarith)) (inv_nonneg.mpr hLtOfLtOfLeIdentity_3.le)
        _ = sc.T * h⁻¹ := mul_comm _ _
        _ ≤ sc.τ := hS.hMulBound_3
  · exact (pow_le_pow_left₀ hPowEqPowPos_3 logInProof_149 c).trans ((pow_le_pow_right₀ hhT (by omega)).trans hS.hPowBound_5)
  · have hG1Impl : (1 : ℝ) ≤ sc.G := coefficientNormInProof.trans sc.maxBound
    exact (pow_le_pow_right₀ hG1Impl (by omega)).trans hS.hPowBound_15

end ArtinLSeries.RampProfiles.PowLeRpowNatCastTheory
