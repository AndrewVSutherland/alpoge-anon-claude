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

theorem powLeGam (TorsionValuationSubringCondition gam_2 : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ c₀ : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ c : ℕ, c₀ ≤ c →
    ∀ (T ε₁ : ℝ) (κ r q₁ q' : ℕ), 100 ≤ T → 0 < ε₁ → ε₁ ≤ 1 / 10 → 1 ≤ r → 1 ≤ κ → 1 ≤ q₁ →
    (q₁ : ℝ) * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ q' → (C / ε₁) ^ (2 * r) * T ^ c ≤ q₁ →
    ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ q' ∧ ((TorsionValuationSubringCondition : ℝ) / ε₁) ^ (2 * r) * ((κ : ℝ) * r) ^ TorsionValuationSubringCondition * T ^ gam_2 ≤ N ∧
      (N : ℝ) * (TorsionValuationSubringCondition : ℝ) ^ r * ((κ : ℝ) * r) ^ TorsionValuationSubringCondition * T ^ 4 ≤ q' ∧
      (q₁ : ℝ) * (TorsionValuationSubringCondition : ℝ) ^ r * ((κ : ℝ) * r) ^ TorsionValuationSubringCondition * T ^ gam_2 ≤ N ∧ ((TorsionValuationSubringCondition : ℝ) / ε₁) ^ r * T ^ gam_2 ≤ q₁ := by
  refine ⟨(TorsionValuationSubringCondition : ℝ) + 1, by have : (0 : ℝ) ≤ TorsionValuationSubringCondition := Nat.cast_nonneg _; linarith, gam_2 + 5, ?_⟩
  intro C hC c hc T ε₁ κ r q₁ q' hT hε hε' hr hκ hq₁ hq' realInProof_85
  have hCastNonnegIdentity_22 : (0 : ℝ) ≤ TorsionValuationSubringCondition := Nat.cast_nonneg _
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hcomapImpl : (1 : ℝ) ≤ C := by linarith
  have hLeMaxLeftIdentity_19 : (TorsionValuationSubringCondition : ℝ) ≤ C := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max (TorsionValuationSubringCondition : ℝ) 1 := ⟨_, rfl⟩
  have hD1 : (1 : ℝ) ≤ D := hD ▸ le_max_right _ _
  have nextCoeffInProof : D ≤ C := hD ▸ max_le hLeMaxLeftIdentity_19 hcomapImpl
  have hLeMaxLeftIdentity_27 : (TorsionValuationSubringCondition : ℝ) ≤ D := hD ▸ le_max_left _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (κ : ℝ) * r := ⟨_, rfl⟩
  have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA1 : (1 : ℝ) ≤ A := hA ▸ one_le_mul_of_one_le_of_one_le hOneStrictBound_3 hr1
  have hq1Impl : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  rw [Nat.cast_mul, ← hA] at hq'
  rw [← hA]
  have hLeDivIffIdentity_4 : (1 : ℝ) ≤ C / ε₁ := by rw [le_div_iff₀ hε]; linarith
  have isPreconnectedInProof_12 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ coefficientNormInProof
  have hGamEqPowLePowRight_4 : T ^ gam_2 ≤ T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hPowIdentity_634 : ((TorsionValuationSubringCondition : ℝ) / ε₁) ^ r ≤ (C / ε₁) ^ (2 * r) :=
    (pow_le_pow_left₀ (div_nonneg hCastNonnegIdentity_22 hε.le) (div_le_div_of_nonneg_right hLeMaxLeftIdentity_19 hε.le) r).trans
      (pow_le_pow_right₀ hLeDivIffIdentity_4 (by omega))
  have hFderivIdentity_10 : ((TorsionValuationSubringCondition : ℝ) / ε₁) ^ (2 * r) ≤ q₁ :=
    calc ((TorsionValuationSubringCondition : ℝ) / ε₁) ^ (2 * r) ≤ (C / ε₁) ^ (2 * r) :=
          pow_le_pow_left₀ (div_nonneg hCastNonnegIdentity_22 hε.le) (div_le_div_of_nonneg_right hLeMaxLeftIdentity_19 hε.le) _
      _ ≤ (C / ε₁) ^ (2 * r) * T ^ c := le_mul_of_one_le_right (by positivity) isPreconnectedInProof_12
      _ ≤ q₁ := realInProof_85
  have hDr : (1 : ℝ) ≤ D ^ r := one_le_pow₀ hD1
  have clsInProof_12 : (1 : ℝ) ≤ A ^ TorsionValuationSubringCondition := one_le_pow₀ hA1
  have hGamEqOneLePow : (1 : ℝ) ≤ T ^ gam_2 := one_le_pow₀ coefficientNormInProof
  have hPowEqLeTrans_15 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ coefficientNormInProof
  have hPowEqPowLePowLeft_47 : (TorsionValuationSubringCondition : ℝ) ^ r ≤ D ^ r := pow_le_pow_left₀ hCastNonnegIdentity_22 hLeMaxLeftIdentity_27 r
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (q₁ : ℝ) * D ^ r * A ^ TorsionValuationSubringCondition * T ^ gam_2 := ⟨_, rfl⟩
  have hX1 : (1 : ℝ) ≤ X := hX ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq1Impl hDr) clsInProof_12) hGamEqOneLePow
  have hClosedBallMembership : (0 : ℝ) ≤ X := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈X⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨N, by omega, ?_⟩
  have hNX : X ≤ (N : ℝ) := by rw [hN]; push_cast; linarith [Nat.le_ceil X]
  have hPowBound_4 : (N : ℝ) ≤ 3 * X := by rw [hN]; push_cast; linarith [Nat.ceil_lt_add_one hClosedBallMembership]
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = D ^ r * A ^ TorsionValuationSubringCondition * T ^ 4 := ⟨_, rfl⟩
  have hF1Impl : (1 : ℝ) ≤ F := hF ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hDr clsInProof_12) hPowEqLeTrans_15
  have hmainImpl : 3 * X * F ≤ q' := by
    have e1 : 3 * X * F = q₁ * (D ^ r * D ^ r) * (A ^ TorsionValuationSubringCondition * A ^ TorsionValuationSubringCondition) * (3 * (T ^ gam_2 * T ^ 4)) := by
      rw [hX, hF]; ring
    have b1Impl : D ^ r * D ^ r ≤ C ^ (2 * r) := by
      rw [← pow_add, two_mul]; exact pow_le_pow_left₀ (by linarith) nextCoeffInProof _
    have b2Impl : A ^ TorsionValuationSubringCondition * A ^ TorsionValuationSubringCondition ≤ A ^ (2 * C) := by
      rw [← pow_add, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hA1
      push_cast; linarith
    have b3Impl : 3 * (T ^ gam_2 * T ^ 4) ≤ T ^ (2 * c) := by
      rw [← pow_add]
      calc 3 * T ^ (gam_2 + 4) ≤ T * T ^ (gam_2 + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = T ^ (gam_2 + 5) := by ring
        _ ≤ T ^ (2 * c) := pow_le_pow_right₀ coefficientNormInProof (by omega)
    have hq0Impl : (0 : ℝ) ≤ q₁ := by linarith
    have hA0Impl : (0 : ℝ) ≤ A := by linarith
    rw [e1]
    refine le_trans ?_ hq'
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left b1Impl hq0Impl) b2Impl (by positivity)
      (by positivity)) b3Impl (by positivity)
      (mul_nonneg (by positivity) (Real.rpow_nonneg hA0Impl _))
  have hLtOfLtOfLeDistinct : (0 : ℝ) ≤ A ^ TorsionValuationSubringCondition := by linarith
  have hGamIdentity_12 : (0 : ℝ) ≤ T ^ gam_2 := by linarith
  have hPowEqInvPow : (0 : ℝ) ≤ T ^ 4 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (N : ℝ) ≤ 3 * X := hPowBound_4
      _ ≤ 3 * X * F := le_mul_of_one_le_right (by linarith) hF1Impl
      _ ≤ q' := hmainImpl
  · refine le_trans ?_ hNX
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hFderivIdentity_10.trans (le_mul_of_one_le_right (by linarith) hDr)) hLtOfLtOfLeDistinct) hGamIdentity_12
  · calc (N : ℝ) * (TorsionValuationSubringCondition : ℝ) ^ r * A ^ TorsionValuationSubringCondition * T ^ 4 = N * ((TorsionValuationSubringCondition : ℝ) ^ r * A ^ TorsionValuationSubringCondition * T ^ 4) := by ring
      _ ≤ 3 * X * F := by
          rw [hF]
          exact mul_le_mul hPowBound_4 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPowEqPowLePowLeft_47 hLtOfLtOfLeDistinct)
            hPowEqInvPow) (by positivity) (by linarith)
      _ ≤ q' := hmainImpl
  · refine le_trans ?_ hNX
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPowEqPowLePowLeft_47 (by linarith)) hLtOfLtOfLeDistinct) hGamIdentity_12
  · exact le_trans (mul_le_mul hPowIdentity_634 hGamEqPowLePowRight_4 hGamIdentity_12 (by positivity)) realInProof_85

end ArtinLSeries.RampProfiles.PowLeRpowNatCastTheory
