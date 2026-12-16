module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses
public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition
public import P.ResidueBoxFamilies.ProductApproximation.ExpToNat

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory.CeilNonnegNonemptyOfSumNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

theorem existsMatrixSubring (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (σ : Type) [Fintype σ]
      (q q₁ q₁' q₂ q₃ : ℕ) (a b : σ → MatrixInProof) (m r : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    OrderReductionHypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em →
    ∀ (α : σ) (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → (Q : ℝ) ≤ q → Nonempty (w.AtTopMeasureCondition sc Q ((b α).of_applyInProof h η)) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hH ce
  refine ⟨cF + 3, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em hy α Q _ hPowBound_80 hQq
  have hS := hy.isDedekindDomainNeIsIntegral
  have hst := hy.step
  have coefficientNormInProof : 1 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < sc.T := by linarith
  have hη : 0 < η := hst.subringMembershipIdentity
  have existsCongr : η ≤ 1 / 50 := by linarith [hst.arithmeticPos]
  have hh : 0 < h := lt_of_lt_of_le (pow_pos hT0Impl c) hS.hPowLeH
  have hhT : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hS.hPowLeH
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hhT coefficientNormInProof
  have hΘ : 100 ≤ Θ := hst.ge
  have hPowEqLeTrans : Θ ^ 3 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega : 3 ≤ c)) hst.pow_le
  have toIntegerInProof : Θ ^ 3 = Θ * (Θ * Θ) := by ring
  have hsq1 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ (by linarith)
  have hsq2 : 100 * (Θ * Θ) ≤ Θ * (Θ * Θ) := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have hPowBound_3 : Θ ≤ sc.T := by nlinarith
  have hk0Impl : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hy.hValueNonpos
  set k₁ : ℤ := ⌈Real.log 2 / η⌉ with hk₁
  have hb := hy.logInProof_85 α
  obtain ⟨hsr, hle1, hdiscInProof_2, -⟩ := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.measurableConditionOfApply_2 (b α) hb hh hη existsCongr
  set g := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr k₀ k₁ with hg
  have hβ : g.β = h * Real.exp (k₀ * η) := rfl
  have hE1 : Real.exp (k₀ * η) ≤ 1 := by
    calc Real.exp (k₀ * η) ≤ Real.exp 0 := Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg hk0Impl hη.le)
      _ = 1 := Real.exp_zero
  have hMulBound_42 : 1 ≤ Real.exp (k₀ * η) * Θ := by
    have e1 : Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) = 1 := by
      rw [← Real.exp_add]; simp
    calc (1 : ℝ) = Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) := e1.symm
      _ ≤ Real.exp (k₀ * η) * Θ := mul_le_mul_of_nonneg_left hy.expBound_4 (Real.exp_pos _).le
  have hExpPosIdentity : 0 < g.β := g.hValuePos
  have formHeightInProof_10 : g.β ≤ h := by
    rw [hβ]
    calc h * Real.exp (k₀ * η) ≤ h * 1 := mul_le_mul_of_nonneg_left hE1 hh.le
      _ = h := mul_one h
  have hMulEqBy_50 : h ≤ g.β * Θ := by
    rw [hβ]
    calc h = h * 1 := (mul_one h).symm
      _ ≤ h * (Real.exp (k₀ * η) * Θ) := mul_le_mul_of_nonneg_left hMulBound_42 hh.le
      _ = h * Real.exp (k₀ * η) * Θ := by ring
  have hMulEqBy_265 : h ≤ sc.T * g.β := by
    calc h ≤ g.β * Θ := hMulEqBy_50
      _ ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hPowBound_3 hExpPosIdentity.le
      _ = sc.T * g.β := mul_comm _ _
  have logInProof_149 : g.β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right formHeightInProof_10 hT0Impl.le
  have hLeTransIdentity_43 : (g.β * sc.T) ^ cF ≤ (h * sc.T) ^ c :=
    (pow_le_pow_left₀ (by positivity) logInProof_149 cF).trans (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega))
  have hCeilNonnegIdentity : 0 ≤ k₁ := Int.ceil_nonneg (div_nonneg (Real.log_nonneg one_le_two) hη.le)
  have hkkImpl : 0 ≤ k₁ - k₀ := by have := hy.hValueNonpos; omega
  have hKr : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg hkkImpl
    exact_mod_cast h1
  have hLogEqCeilLtAddOne_6 : (k₁ : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
  have hl2Impl := Real.log_two_lt_d9
  have hLogEqLogNonneg : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hAddEqBy_207 : (k₁ : ℝ) ≤ Θ + 1 := by
    have hdivImpl : Real.log 2 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      have : Real.log 2 ≤ 1 := by linarith
      nlinarith [inv_pos.2 hη]
    linarith [hst.eta]
  have hMulEqBy_169 : (k₁ : ℝ) * η ≤ 1 := by
    have h1 := mul_lt_mul_of_pos_right hLogEqCeilLtAddOne_6 hη
    have e : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith [hst.arithmeticPos]
  have hMulEqBy_111 : -((k₀ : ℝ) * η) ≤ Θ := by
    linarith [Real.add_one_le_exp (-((k₀ : ℝ) * η)), hy.expBound_4]
  have hMulEqBy_184 : -(k₀ : ℝ) ≤ Θ * Θ := by
    have e : -(k₀ : ℝ) = -((k₀ : ℝ) * η) * η⁻¹ := by
      rw [neg_mul, mul_assoc, mul_inv_cancel₀ hη.ne', mul_one]
    rw [e]
    calc -((k₀ : ℝ) * η) * η⁻¹ ≤ Θ * η⁻¹ := mul_le_mul_of_nonneg_right hMulEqBy_111 (inv_pos.2 hη).le
      _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left hst.eta (by linarith)
  have hOneLeMul_2 : ((g.K : ℕ) : ℝ) ≤ sc.T := by
    show (((k₁ - k₀).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKr]
    linarith
  have hExpEqBy_8 : Real.exp ((g.K : ℕ) * g.η) ≤ sc.T := by
    show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKr, sub_mul, sub_eq_add_neg, Real.exp_add]
    have h1 : Real.exp ((k₁ : ℝ) * η) ≤ 3 := by
      calc Real.exp ((k₁ : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.2 hMulEqBy_169
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp ((k₁ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) ≤ 3 * Θ :=
          mul_le_mul h1 hy.expBound_4 (Real.exp_pos _).le (by norm_num)
      _ ≤ sc.T := by linarith
  have hPowBound_72 : sc.T ^ cF ≤ g.β := by
    have h1 : sc.T ^ cF * Θ ≤ g.β * Θ := by
      calc sc.T ^ cF * Θ ≤ sc.T ^ cF * sc.T := mul_le_mul_of_nonneg_left hPowBound_3 (by positivity)
        _ = sc.T ^ (cF + 1) := (pow_succ _ _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
        _ ≤ h := hS.hPowLeH
        _ ≤ g.β * Θ := hMulEqBy_50
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hW : SubringOrderExponentTestData cF sc g sc.T := by
    refine ⟨hOneLeMul_2, hExpEqBy_8, hPowBound_72, hLeTransIdentity_43.trans hS.mulBoundInProof_2, hLeTransIdentity_43.trans hS.hPowBound, hS.realInProof_7, ?_, hS.powBoundInProof_17⟩
    intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))
    gcongr
  have hτ : g.β⁻¹ ≤ sc.τ := by
    refine le_trans ?_ hS.hMulBound_3
    rw [inv_eq_one_div, div_le_iff₀ hExpPosIdentity]
    calc (1 : ℝ) = h⁻¹ * h := (inv_mul_cancel₀ hh.ne').symm
      _ ≤ h⁻¹ * (sc.T * g.β) := mul_le_mul_of_nonneg_left hMulEqBy_265 (inv_pos.2 hh).le
      _ = sc.T * h⁻¹ * g.β := by ring
  have hm : r ≤ sc.n := by exact_mod_cast hy.r_le
  have hMeasurableConditionIdentity_3 : MeasurableCondition sc.n ((b α).of_applyInProof h η) :=
    ⟨hsr.1, hsr.2.1, hsr.2.2.1, fun j hj => hsr.2.2.2 j (hm.trans hj)⟩
  have hY : 0 ≤ sc.Y ^ sc.n := by
    obtain ⟨PrImpl, primeInProof_32⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
    have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := ((sc.existsComputableEffectiveCase PrImpl primeInProof_32).1).trans (sc.existsComputableEffectiveCase PrImpl primeInProof_32).2
    have hLoNonneg_2 : 0 ≤ sc.lo := le_trans (by positivity) hS.mulBoundInProof_2
    exact pow_nonneg (hLoNonneg_2.trans hLtOfMulLtMulLeft) _
  have hMulLeAlgebraicNumbers : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q :=
    (mul_le_mul_of_nonneg_left hLeTransIdentity_43 hY).trans (hy.hPowBound_38.trans hPowBound_80)
  have hAevalGtElim : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hLogLePow_12 : Real.log Q ≤ sc.T :=
    ((Real.log_le_log hAevalGtElim hQq).trans hy.hCardBound).trans hPowBound_3
  exact hF w sc g hW (hLeTransIdentity_43.trans hS.hPowBound_5) hS.fderivEqElim hτ ((b α).of_applyInProof h η) Q hMeasurableConditionIdentity_3 hdiscInProof_2 hle1 hMulLeAlgebraicNumbers hLogLePow_12

end ArtinLSeries.RampProfiles.PowLeNamesTheory.CeilNonnegNonemptyOfSumNeZeroTheory
