module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog2
public import P.ResidueBoxFamilies.FamilyClosenessBounds.NeZeroCard

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BaseBoxTheory.ExistsPrimeLtAndLeTwoMulFloorPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter ArtinLSeries.Base

theorem logLeOfApply_2 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ cS c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ),
    InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R →
    ∀ P : MatrixInProof, P.SubringLamCondition m (-(kl : ℤ)) hMap →
      (∀ (Q : ℕ) [NeZero Q], ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ Real.log Q →
        Real.log Q ≤ sc.T / 4 → Nonempty (w.AtTopMeasureCondition sc Q (P.of_applyInProof h η))) ∧
      ∀ (q : ℕ) [NeZero q], (16 / ε) ^ m * sc.T ^ cS ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ : NeZeroFamZModCellData w sc q (P.of_applyInProof h η), NeZeroSubmoduleZModData ζ := by
  obtain ⟨hScIdentity_24, hce⟩ := ArtinLSeries.BoxShearEstimates.logInProof_10 hH
  refine ⟨hScIdentity_24, fun ce hPowIdentity_106 => ?_⟩
  obtain ⟨cS, hcSImpl⟩ := hce ce hPowIdentity_106
  refine ⟨cS, max cS 3, fun C c hc B x w sc h η ε Θ m κ kl hMap N R hS P hP => ?_⟩
  have hLeTransIdentity_131 : cS ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  have hη := hS.hη
  have existsCongr := hS.existsCongr
  have hε := hS.ε_pos
  have hε' := hS.cardDepLe
  have hΘ := hS.leTransLe
  have hLe_78 := hS.hLe_39
  have hLe_80 := hS.hLe_37
  have hPowBound_3 : Θ ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith) hc3) hS.hPowBound_11
  have hPowEqLeTrans : Θ ^ 3 = Θ * Θ * Θ := by ring
  have hPowEqMulNonneg : 100 * Θ ≤ Θ * Θ := by nlinarith
  have hMulIdentity_448 : 100 * (Θ * Θ) ≤ Θ * Θ * Θ := by nlinarith
  have hTBound_2 : 100 ≤ sc.T := by nlinarith
  have hT0Impl : 0 < sc.T := by linarith
  have hOneDivIdentity_3 : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith [show (10 : ℝ)⁻¹ = 1 / 10 by norm_num]
  have hLogEqLogNonneg_81 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
  have hLogIdentity_125 : Real.log ε⁻¹ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hε)
    linarith
  have hLogIdentity_3 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hLogEqLogNonneg_28 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he1 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hExpEqExpLeExp_5 : Real.exp η ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have hExpEqExpLeExp_10 : Real.exp (2 * η) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have hExpEqBy_93 : Real.exp (2 * η) < 2.7182818286 := by
    have := Real.exp_one_lt_d9
    linarith
  have hLogIdentity_7 : (hMap : ℝ) * η < Real.log 2 + η := by
    have h1 : (hMap : ℝ) < Real.log 2 / η + 1 := by
      rw [hS.hLogIdentity]
      exact Nat.ceil_lt_add_one (div_nonneg hLogEqLogNonneg_28 hη.le)
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have existsDenCast : (kl : ℝ) * η < Real.log ε⁻¹ + η := by
    have h1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
      rw [hS.finCasesEq]
      exact Nat.ceil_lt_add_one (div_nonneg hLogEqLogNonneg_81 hη.le)
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have hAddEqBy_106 : (hMap : ℝ) ≤ Θ + 1 := by
    have h1 : (hMap : ℝ) < Real.log 2 / η + 1 := by
      rw [hS.hLogIdentity]
      exact Nat.ceil_lt_add_one (div_nonneg hLogEqLogNonneg_28 hη.le)
    have h2 : Real.log 2 / η ≤ 1 * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hLogIdentity_3.le hLe_80 (inv_nonneg.mpr hη.le) (by norm_num)
    linarith
  have hAddEqBy_104 : (kl : ℝ) ≤ Θ * Θ + 1 := by
    have h1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
      rw [hS.finCasesEq]
      exact Nat.ceil_lt_add_one (div_nonneg hLogEqLogNonneg_81 hη.le)
    have h2 : Real.log ε⁻¹ / η ≤ Θ * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hLogIdentity_125 hLe_80 (inv_nonneg.mpr hη.le) (by linarith)
    linarith
  have hn0Impl : ⌊8 / ε⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by rw [le_div_iff₀ hε]; linarith)).ne'
  obtain ⟨q₀, hExistsPrimeLtAndLeTwoMulExp, hExistsPrimeLtAndLeTwoMul_2, hShiftLastCoordEqBy⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊8 / ε⌋₊ hn0Impl
  have hMulEqBy_254 : 8 * ε⁻¹ ≤ (q₀ : ℝ) := by
    have h1 := Nat.lt_floor_add_one (8 / ε)
    have h2 : ((⌊8 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ q₀ := by exact_mod_cast hExistsPrimeLtAndLeTwoMul_2
    have h3 : (8 : ℝ) / ε = 8 * ε⁻¹ := div_eq_mul_inv _ _
    linarith
  have hByIdentity_774 : (q₀ : ℝ) ≤ 16 / ε := by
    have h1 : (q₀ : ℝ) ≤ 2 * ((⌊8 / ε⌋₊ : ℕ) : ℝ) := by exact_mod_cast hShiftLastCoordEqBy
    have h2 := Nat.floor_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hε.le)
    have h3 : (16 : ℝ) / ε = 2 * (8 / ε) := by ring
    linarith
  have hByIdentity_513 : (q₀ : ℝ) ≤ sc.T := by
    have h3 : (16 : ℝ) / ε = 16 * ε⁻¹ := by ring
    nlinarith
  have hSup := hcSImpl c hLeTransIdentity_131 B x w sc h η m (-(kl : ℤ)) (hMap : ℤ) q₀
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hS.isDedekindDomainNeIsIntegral hS.subfieldIdentity_2 hη existsCongr
    (by omega) hExistsPrimeLtAndLeTwoMulExp hByIdentity_513
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log 2 + Real.log ε⁻¹ + 2 * η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (inv_pos.mpr hε)]
        have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hTBound_2
        have h2 : 8 * ε⁻¹ * (99 / 100) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) :=
          mul_le_mul hMulEqBy_254 (by linarith) (by norm_num) (by positivity)
        have h3 : 2 * ε⁻¹ * Real.exp (2 * η) ≤ 2 * ε⁻¹ * 2.7182818286 :=
          mul_le_mul_of_nonneg_left hExpEqBy_93.le (by positivity)
        nlinarith)
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log ε⁻¹ + η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_log (inv_pos.mpr hε)]
        have h1 : ε⁻¹ * Real.exp η ≤ Θ * 3 :=
          mul_le_mul hLe_78 (by linarith) (Real.exp_pos _).le (by linarith)
        nlinarith)
    (by
      have hβ := hS.hExistsCongrBound_2
      simp only [expMulPos] at hβ
      convert hβ using 3 <;> (push_cast; ring))
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log 2 + η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_log (by norm_num)]
        nlinarith)
    (by
      push_cast
      nlinarith)
    hS.natAbsLeSubgroup le_rfl le_rfl
  obtain ⟨sinInProof_4, hcell⟩ := hSup P hP
  refine ⟨fun Q hAevalGtElim hQ1Impl hQ2Impl => @sinInProof_4 Q hAevalGtElim hQ1Impl hQ2Impl, fun q hq0Impl hq1Impl hq2Impl => @hcell q hq0Impl ?_ hq2Impl⟩
  have expInProof_148 : (0 : ℝ) < 16 / ε := div_pos (by norm_num) hε
  have hpos : 0 < (16 / ε) ^ m * sc.T ^ cS := mul_pos (pow_pos expInProof_148 m) (pow_pos hT0Impl cS)
  have h1 := Real.log_le_log hpos hq1Impl
  rw [Real.log_mul (pow_pos expInProof_148 m).ne' (pow_pos hT0Impl cS).ne', Real.log_pow, Real.log_pow] at h1
  have hNormEqNormPosIff : (0 : ℝ) < q₀ := by exact_mod_cast hExistsPrimeLtAndLeTwoMulExp.pos
  have hlq := Real.log_le_log hNormEqNormPosIff hByIdentity_774
  have h2 : (m : ℝ) * Real.log q₀ ≤ m * Real.log (16 / ε) := mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
  linarith

end ArtinLSeries.Base.BaseBoxTheory.ExistsPrimeLtAndLeTwoMulFloorPosTheory
