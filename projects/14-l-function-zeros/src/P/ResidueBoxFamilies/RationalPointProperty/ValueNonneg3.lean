module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.SubringIdentityIdentity
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.RationalPointProperty.SubmoduleLeAdd
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictLog
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictGtCard
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictLeCard

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.SubringMatrixCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter

theorem valueNonneg_233 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N],
    InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : FamImpl w (BoxShearEstimates.Box fun _ : matrixInProof_2 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      RationalPointInProof y R' D o → distLeAdd y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      AlgebraMapCondition_2 sc (fun α : matrixInProof_2 κ m => (matrixInProof_128 η m α.2).of_applyInProof h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc W ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η), (∀ α, NeZeroSubmoduleZModData (ζ α)) →
        Le zMod_2 y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) e₁) →
      RationalPointInProof (restrictImpl 1 (fun _ : matrixInProof_2 κ m => q) y) (R' + Θ ^ C) (D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ => ⟨4, 280, ?_⟩⟩
  intro C c hC hc B x w sc h η ε Θ m κ kl hMap N R _ hS W q q₁ _ _ _ hWDvdN hqW hLeTransIdentity_10 hq₁ y R' D o U δ e₁ Λ e hMapInjectiveDistinct hD0
    isHomogeneousTotalDegree_4 ho hElimGtFlag hδ he₁ he hΛ hPowBound_91 extInProof hU2Impl logHeightLeNum hmodImpl hAlgebraMapIffValuation hupImpl
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hS.subfieldIdentity_2.1
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have hPowLeT_3 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have hcoordEach_2 : (4 : ℝ) ≤ sc.T := le_trans (by norm_num) hPowLeT_3
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hcoordEach_2
  have hLamEqZeroLe : (10 : ℝ) ^ (50 : ℕ) ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  clear hT
  have hΘ : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hSqrtBound_4 : Θ ^ 5 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) hS.hPowBound_11
  have hPowEqPowPos_2 : 100 * Θ ^ 4 ≤ sc.T := by
    have h' : 100 * Θ ^ 4 ≤ Θ ^ 5 := by
      rw [show Θ ^ 5 = Θ * Θ ^ 4 by ring]
      exact mul_le_mul_of_nonneg_right hΘ (pow_nonneg hFrameIdentity_4 4)
    linarith
  have cardInProof_130 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)) hSqrtBound_4
  have hσ1 : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ hOneStrictBound_2
  have isPreconnectedInProof_12 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ coefficientNormInProof hk
  have hh : sc.T ^ c ≤ h := hS.isDedekindDomainNeIsIntegral.hPowLeH
  have hh1Impl : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hh
  have subgroupInProof_18 : sc.T ^ 6 ≤ h := le_trans (isPreconnectedInProof_12 6 (by omega)) hh
  have logInProof_157 : Real.log (h * sc.T) ≤ Θ := hS.hLogBound_11
  have hPowIdentity_961 : (h * sc.T) ^ c ≤ sc.ω.Λ := hS.isDedekindDomainNeIsIntegral.hPowBound
  set H := h * sc.T with hPInProof_3
  have hTsubH : sc.T ≤ H := by rw [hPInProof_3]; exact le_mul_of_one_le_left hT0Impl.le hh1Impl
  have expInProof_149 : (1 : ℝ) ≤ H := le_trans coefficientNormInProof hTsubH
  have hH0 : 0 < H := by linarith
  have hPowEqLeTrans_114 : (10 : ℝ) ^ 9 ≤ H := le_trans hPowLeT_3 hTsubH
  have hPowEqLeSelfPow_44 : (10 : ℝ) ≤ H := le_trans (by norm_num) hPowEqLeTrans_114
  have hr : ElimBoundHRData (H ^ 2) sc.T (1 / sc.T) :=
    { hPowLeS := le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_left₀ (by norm_num) hPowEqLeSelfPow_44 2)
      hPowBound_6 := hPowLeT_3
      hSBound := le_trans hTsubH (le_self_pow₀ expInProof_149 (by norm_num))
      hPowLeS_2 := by
        calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
          _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right subgroupInProof_18 (by positivity)
          _ ≤ h ^ 2 * sc.T ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ hh1Impl (by norm_num)) (by positivity)
          _ = H ^ 2 := by rw [hPInProof_3]; ring
      hLe_9 := le_rfl
      hOneBound := by rw [div_le_one hT0Impl]; exact coefficientNormInProof
      elimBound := ⟨sc.ω, by
        calc (H ^ 2) ^ 140 = H ^ 280 := by ring
          _ ≤ H ^ c := pow_le_pow_right₀ expInProof_149 (by omega)
          _ ≤ sc.ω.Λ := hPowIdentity_961⟩ }
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by
    simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
  have hLogBound_38 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hprodImpl : Real.log (∏ _α : matrixInProof_2 κ m, (N : ℝ)) ≤ (Θ ^ 2) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
    have hLe_51 : (κ : ℝ) ≤ Θ := hS.realInProof_13
    have hMBound_6 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith [hS.realInProof_9]
    calc (κ : ℝ) * (m + 1) * Real.log N ≤ Θ * (2 * Θ) * Θ := by
          apply mul_le_mul _ hS.expBound_3 hLogBound_38 (mul_nonneg hFrameIdentity_4 (by linarith))
          exact mul_le_mul hLe_51 hMBound_6 (by positivity) hFrameIdentity_4
      _ ≤ (Θ ^ 2) ^ 2 := by
          rw [show Θ * (2 * Θ) * Θ = 2 * Θ ^ 3 by ring, show (Θ ^ 2) ^ 2 = Θ * Θ ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hFrameIdentity_4 3)
  set s := sc.T ^ (1 / 2 : ℝ) with hsdef
  have hs0 : 0 ≤ s := Real.rpow_nonneg hT0Impl.le _
  have hss : s * s = sc.T := by rw [hsdef, ← Real.rpow_add hT0Impl]; norm_num
  have hs2Impl : 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have : s * s < 2 * 2 := mul_self_lt_mul_self hs0 hlt
    linarith
  have hsTImpl : s ≤ sc.T / 2 := by
    have : 2 * s ≤ s * s := mul_le_mul_of_nonneg_right hs2Impl hs0
    linarith
  have hHR : R' ≤ s := by linarith
  have hLogBound_37 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log hT0Impl hTsubH) logInProof_157
  have hLogBound_55 : Real.log Θ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Θ)
    linarith
  have hK : 20 * ((1 : ℝ≥0) : ℝ) * Θ ^ 2 * (1 + Real.log (Θ ^ 2 / (1 / sc.T))) + 2 ≤ Θ ^ 4 := by
    rw [NNReal.coe_one, one_div, div_inv_eq_mul, Real.log_mul (pow_pos (by linarith) 2).ne' hT0Impl.ne',
      Real.log_pow]
    have hA : 1 + (((2 : ℕ) : ℝ) * Real.log Θ + Real.log sc.T) ≤ 4 * Θ := by push_cast; linarith
    have hQ : 100 * Θ ^ 3 ≤ Θ ^ 4 := by
      calc 100 * Θ ^ 3 = Θ ^ 3 * 100 := by ring
        _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left hΘ (pow_nonneg hFrameIdentity_4 3)
        _ = Θ ^ 4 := by ring
    have hR3 : (1 : ℝ) ≤ Θ ^ 3 := one_le_pow₀ hOneStrictBound_2
    calc 20 * 1 * Θ ^ 2 * (1 + (((2 : ℕ) : ℝ) * Real.log Θ + Real.log sc.T)) + 2
        ≤ 20 * 1 * Θ ^ 2 * (4 * Θ) + 2 := by gcongr
      _ = 80 * Θ ^ 3 + 2 := by ring
      _ ≤ Θ ^ 4 := by linarith
  have hρ : ((1 : ℝ≥0) : ℝ) ≤ sc.T := by rw [NNReal.coe_one]; exact coefficientNormInProof
  have hRT : R' ≤ sc.T := by linarith
  have hR'' : R' + 20 * ((1 : ℝ≥0) : ℝ) * Θ ^ 2 * (1 + Real.log (Θ ^ 2 / (1 / sc.T))) + 2 ≤ sc.T := by
    linarith
  have hD' : D ≤ H ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by positivity)]
    calc D * 10 ^ 9 ≤ D * H := mul_le_mul_of_nonneg_left hPowEqLeTrans_114 hD0
      _ ≤ H * H := mul_le_mul_of_nonneg_right isHomogeneousTotalDegree_4 hH0.le
      _ = H ^ 2 := by ring
  have key := rationalPointRestrict hr 1 hρ (fun _ : matrixInProof_2 κ m => q) hσ1 cardInProof_130 hprodImpl hRT hR'' hD' logHeightLeNum
  refine rationalPoint key ?_ ?_ ?_
  ·
    have : Θ ^ 4 ≤ Θ ^ C := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
    linarith
  ·
    rw [Real.log_pow]
    have hMulEqBy_71 : 4 * Θ ≤ sc.T := by
      calc 4 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) hFrameIdentity_4
        _ = Θ ^ 2 := by ring
        _ ≤ sc.T := cardInProof_130
    have hLe_56 : sc.T ^ 7 ≤ sc.T ^ c := isPreconnectedInProof_12 7 (by omega)
    have h6Impl : 0 ≤ sc.T ^ 6 := by positivity
    have h' : 2 * sc.T ^ 6 * (((2 : ℕ) : ℝ) * Real.log H) ≤ sc.T ^ 7 := by
      push_cast
      calc 2 * sc.T ^ 6 * (2 * Real.log H) = sc.T ^ 6 * (4 * Real.log H) := by ring
        _ ≤ sc.T ^ 6 * sc.T := mul_le_mul_of_nonneg_left (by linarith) h6Impl
        _ = sc.T ^ 7 := by ring
    linarith
  ·
    have h10Impl : (10 : ℝ) ≤ sc.T ^ (1 / 50 : ℝ) := by
      calc (10 : ℝ) = ((10 : ℝ) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ sc.T ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) hLamEqZeroLe (by norm_num)
    have hExpIdentity_6 : (2 * ((1 : ℝ≥0) : ℝ) + 3) * (1 / sc.T) ≤ sc.T ^ (-(49 / 50 : ℝ)) := by
      calc (2 * ((1 : ℝ≥0) : ℝ) + 3) * (1 / sc.T) = 5 * sc.T ^ (-1 : ℝ) := by
            rw [NNReal.coe_one, Real.rpow_neg_one]
            ring
        _ ≤ sc.T ^ (1 / 50 : ℝ) * sc.T ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hT0Impl.le _)
        _ = sc.T ^ (-(49 / 50 : ℝ)) := by
            rw [← Real.rpow_add hT0Impl]
            norm_num
    linarith

end ArtinLSeries.Base.SubringMatrixCondition_2
