module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.RangeFilter
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.ResidueBoxFamilies.RationalPointProperty.AddRightEmbeddingValRev
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct
public import P.ResidueBoxFamilies.RationalPointProperty.SomeRev
public import P.EntropyEstimates.ScaleWindowEstimates.LogLeCoeffCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BaseRpowMulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.Filter ArtinLSeries.CoefficientNets ArtinLSeries.RampProfiles ArtinLSeries.ProjectiveLineCones

theorem existsNeZeroLog_11 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ CsImpl : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N],
    ∀ hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, ZeroFreeHalfPlane.rangeIoi sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.AtTopMeasureCondition sc q (a φ),
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), InjectiveMatrixCondition CsImpl 𝓔 N →
      (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : SpecAlgebraicClosureCarrier, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) ((R : ℝ) / (toNNRealInProof_12 h : ℝ)) (ResidueFamilyEstimates.oneInProof sc 5) := by
  obtain ⟨subringMvPolynomial_2, hCf⟩ := ArtinLSeries.Filter.HrangeHRTheory.logLeCoeffCondition
  refine ⟨0, fun ce _ CsImpl => ⟨subringMvPolynomial_2 + CsImpl + 3, fun C hC => ⟨0, fun c _ => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hS e q _ _ _ _ _ a _ _ 𝓔 hsh _ v hvImpl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hh1Impl : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hS.isDedekindDomainNeIsIntegral.hPowLeH
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith [hS.leTransLe]
  have hLogEqLogNonneg_63 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith [hS.leTransLe])
  have hLogBound_37 : Real.log sc.T ≤ Θ := by
    have := hS.hLogBound_11
    rw [Real.log_mul (by linarith) (by linarith)] at this
    linarith [Real.log_nonneg hh1Impl]
  have hAddBound_35 : (CsImpl : ℝ) ≤ Θ := le_trans (by exact_mod_cast (show CsImpl ≤ C by omega)) hS.realInProof_20
  have hTBound_3 : Θ + 3 * (Θ * Real.log Θ) ≤ Θ ^ 2 := by
    have hs : Real.sqrt Θ ^ 2 = Θ := Real.sq_sqrt hFrameIdentity_4.le
    have hValueNeZero_23 : 10 ≤ Real.sqrt Θ := by
      have := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ Θ by linarith [hS.leTransLe])
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hLogEqLogLeLog_5 : Real.log Θ ≤ 2 * Real.sqrt Θ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hFrameIdentity_4)
      rw [Real.log_sqrt hFrameIdentity_4.le] at h1
      linarith
    have a1 := mul_le_mul_of_nonneg_left hLogEqLogLeLog_5 hFrameIdentity_4.le
    have a2 := mul_le_mul_of_nonneg_left hValueNeZero_23 (mul_nonneg hFrameIdentity_4.le (Real.sqrt_nonneg Θ))
    have a3 : Θ * Real.sqrt Θ * Real.sqrt Θ = Θ ^ 2 := by rw [mul_assoc, ← sq, hs]; ring
    have a4Impl : Θ ≤ Θ * Real.sqrt Θ := le_mul_of_one_le_right hFrameIdentity_4.le (by linarith)
    linarith
  have hLogEqBy_146 : Real.log ((N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl) ≤ Θ ^ 2 := by
    rcases eq_or_ne ((N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl) 0 with h0 | h0
    · rw [h0, Real.log_zero]
      positivity
    · obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h0
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
      rw [Real.log_mul h12 h3, Real.log_mul h1 h2, Real.log_pow, Real.log_pow]
      have hCs : (CsImpl : ℝ) ≠ 0 := fun hc => h2 (by rw [hc]; exact zero_pow (by have := hS.m_pos; omega))
      have hValueNonneg_74 : (0 : ℝ) < CsImpl := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hCs)
      have hLogEqLogLeLog_34 : Real.log CsImpl ≤ Real.log Θ := Real.log_le_log hValueNonneg_74 hAddBound_35
      have realInProof_62 : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
        rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg κ) (Nat.cast_nonneg m) : (0 : ℝ) ≤ κ * m) with hz | hz
        · rw [← hz, Real.log_zero]
          linarith
        · calc Real.log ((κ : ℝ) * m) ≤ Real.log (Θ * Θ) :=
                Real.log_le_log hz (mul_le_mul hS.realInProof_13 hS.realInProof_9 (Nat.cast_nonneg _) hFrameIdentity_4.le)
            _ = 2 * Real.log Θ := by rw [Real.log_mul hFrameIdentity_4.ne' hFrameIdentity_4.ne']; ring
      have t1 := mul_le_mul_of_nonneg_left hLogEqLogLeLog_34 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      have t2 := mul_le_mul_of_nonneg_right hS.realInProof_9 hLogEqLogNonneg_63
      have t3Impl := mul_le_mul_of_nonneg_left realInProof_62 (Nat.cast_nonneg CsImpl : (0 : ℝ) ≤ CsImpl)
      have univPiFinset := mul_le_mul_of_nonneg_right hAddBound_35 (show 0 ≤ 2 * Real.log Θ by linarith)
      linarith [hS.expBound_3]
  have hONonneg_2 : 0 < ResidueFamilyEstimates.oneInProof sc 5 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_pos_of_pos hT0Impl _
  have hPrimrecSuccIdentity : ResidueFamilyEstimates.oneInProof sc 5 ≤ 1 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hlo : Real.log (ResidueFamilyEstimates.oneInProof sc 5)⁻¹ ≤ Θ := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [Real.log_inv, Real.log_rpow hT0Impl]
    linarith [Real.log_nonneg coefficientNormInProof]
  have hϖ : (toNNRealInProof_12 h : ℝ) = 2 / 5 * h := by
    unfold toNNRealInProof_12
    exact Real.coe_toNNReal _ (by linarith)
  have hValueNeZero_16 : (0 : ℝ) < toNNRealInProof_12 h := by rw [hϖ]; linarith
  have hR : Θ ^ subringMvPolynomial_2 * (1 + Real.log (ResidueFamilyEstimates.oneInProof sc 5)⁻¹) ≤ (R : ℝ) / (toNNRealInProof_12 h : ℝ) := by
    calc Θ ^ subringMvPolynomial_2 * (1 + Real.log (ResidueFamilyEstimates.oneInProof sc 5)⁻¹) ≤ Θ ^ subringMvPolynomial_2 * Θ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hS.leTransLe]) (pow_nonneg hFrameIdentity_4.le _)
      _ = Θ ^ (subringMvPolynomial_2 + 2) := by ring
      _ ≤ Θ ^ C := pow_le_pow_right₀ (by linarith [hS.leTransLe]) (by omega)
      _ ≤ (R : ℝ) / (toNNRealInProof_12 h : ℝ) := by
          rw [le_div_iff₀ hValueNeZero_16]
          linarith [hS.hMulBound_2]
  exact hCf w 𝓔 Θ _ hS.leTransLe hS.realInProof_13 hS.realInProof_9 hsh.2.2 hLogEqBy_146 (ResidueFamilyEstimates.oneInProof sc 5) hONonneg_2 hPrimrecSuccIdentity _ hR v hvImpl

end ArtinLSeries.Base.BaseRpowMulTheory
