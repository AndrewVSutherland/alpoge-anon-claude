module
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowRpowInvNatCastInvLeCommTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem nLeSqrt (A : ℝ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (Θ : ℝ) (sc : UltrafilterTendstoAtTopRepData) (M r N : ℕ),
    ResidueFamilyEstimates.TendstoNhdsCondition sc → 100 ≤ Θ → Θ ^ c ≤ sc.T → (M : ℝ) ≤ Θ → r + 1 ≤ M → N ≤ M →
    4 * (((r : ℝ) + 1) * r * (ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt N) +
        8 * ((r : ℝ) + 1) * r * toFunToLex (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) + ResidueFamilyEstimates.oneInProof sc 5) ≤
      Θ ^ (-A) * Real.sqrt M / 10 := by
  classical
  refine ⟨243 * (⌈A⌉₊ + 6), ?_⟩
  intro c hc Θ sc M r N hByIdentity hΘ hPowLeT hMBound_10 hrM hNM
  set a := ⌈A⌉₊ with mvPowerSeriesSlice
  set K := a + 6 with derivInProof_4
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hByIdentity.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have hFrameIdentity_4 : (0 : ℝ) < Θ := lt_of_lt_of_le one_pos hOneStrictBound_2
  have hc1 : 1 ≤ c := le_trans (by omega) hc
  set u := (Θ ^ K)⁻¹ with starProjectionInProof
  have hu0 : 0 ≤ u := by positivity
  have hPowBound_3 : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneStrictBound_2 (by omega)) hPowLeT
  have hpowImpl : ∀ k, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => le_trans (pow_le_pow_right₀ hOneStrictBound_2 hk) hPowLeT
  have hPowBound_100 : Θ ^ K ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := by
    have h := hpowImpl (K * 243) (by omega)
    rw [pow_mul] at h
    calc Θ ^ K = ((Θ ^ K) ^ 243) ^ (((243 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
  have hExpIdentity_6 : ResidueFamilyEstimates.oneInProof sc 5 ≤ u := by
    have e : ResidueFamilyEstimates.oneInProof sc 5 = (sc.T ^ (((243 : ℕ) : ℝ)⁻¹))⁻¹ := by
      unfold ResidueFamilyEstimates.oneInProof
      rw [Real.rpow_neg hT0Impl.le]
      norm_num
    rw [e]
    exact inv_anti₀ (by positivity) hPowBound_100
  have he1 : ResidueFamilyEstimates.oneInProof sc 1 ≤ u := by
    refine le_trans ?_ hExpIdentity_6
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hE1Bound : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hLe_119 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hTuImpl : sc.T⁻¹ ≤ u ^ 2 := by
    have h := hpowImpl (K * 2) (by omega)
    rw [starProjectionInProof, inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) h
  have hLogLePow_14 : (M : ℝ) ≤ sc.T := hMBound_10.trans hPowBound_3
  have hM0Impl : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hsTImpl : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hk : toFunToLex (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * u := by
    unfold toFunToLex
    have h1 : (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) ≤ sc.T⁻¹ := by
      rw [← Real.rpow_mul hT0Impl.le, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have h3 : sc.T ^ (-3 : ℝ) = (sc.T ^ 3)⁻¹ := by
      rw [Real.rpow_neg hT0Impl.le]
      norm_cast
    have h2 : sc.T ^ (-3 : ℝ) * (M * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T⁻¹ := by
      rw [h3]
      have hp : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
      calc (sc.T ^ 3)⁻¹ * (M * sc.T ^ (1 / 1000 : ℝ)) ≤ (sc.T ^ 3)⁻¹ * (sc.T * sc.T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hLogLePow_14 hsTImpl hp hT0Impl.le) (by positivity)
        _ = sc.T⁻¹ := by field_simp
    have h4 : 3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * (M * sc.T ^ (1 / 1000 : ℝ)) ≤
        4 * sc.T⁻¹ := by linarith
    have h5 : Real.sqrt (4 * sc.T⁻¹) ≤ 2 * u := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h6Impl : Real.sqrt sc.T⁻¹ ≤ u := (Real.sqrt_le_sqrt hTuImpl).trans_eq (Real.sqrt_sq hu0)
      linarith
    exact (Real.sqrt_le_sqrt h4).trans h5
  have hk0Impl : 0 ≤ toFunToLex (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have hr : (r : ℝ) + 1 ≤ M := by exact_mod_cast hrM
  have hP : ((r : ℝ) + 1) * r ≤ Θ ^ 2 := by
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    nlinarith
  have hP0 : (0 : ℝ) ≤ ((r : ℝ) + 1) * r := by positivity
  have hsN : Real.sqrt N ≤ Θ := by
    have hN : (N : ℝ) ≤ Θ ^ 2 := by
      have : (N : ℝ) ≤ M := by exact_mod_cast hNM
      nlinarith
    exact (Real.sqrt_le_sqrt hN).trans_eq (Real.sqrt_sq hFrameIdentity_4.le)
  have t1 : ((r : ℝ) + 1) * r * (ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt N) ≤ Θ ^ 2 * (u * Θ) :=
    mul_le_mul hP (mul_le_mul he1 hsN (Real.sqrt_nonneg _) hu0) (by positivity) (by positivity)
  have t2 : 8 * ((r : ℝ) + 1) * r * toFunToLex (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) ≤ 8 * Θ ^ 2 * (2 * u) := by
    have e : 8 * ((r : ℝ) + 1) * r * toFunToLex (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) =
        8 * (((r : ℝ) + 1) * r) * toFunToLex (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hk hk0Impl (by positivity)
  have hPowEqLeTrans : (720 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hvImpl : (Θ ^ 3)⁻¹ ≤ 1 / 720 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    exact hPowEqLeTrans
  have huv : u = (Θ ^ a)⁻¹ * ((Θ ^ 3)⁻¹ * (Θ ^ 3)⁻¹) := by
    rw [starProjectionInProof, derivInProof_4, show a + 6 = a + 3 + 3 by omega, pow_add, pow_add, mul_inv, mul_inv, mul_assoc]
  have hwa : 0 ≤ (Θ ^ a)⁻¹ := by positivity
  have hv0Impl : 0 ≤ (Θ ^ 3)⁻¹ := by positivity
  have hValuePos_47 : Θ ^ 3 * (Θ ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hL : 4 * (Θ ^ 2 * (u * Θ) + 8 * Θ ^ 2 * (2 * u) + u) ≤ (Θ ^ a)⁻¹ / 10 := by
    have h2 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
    have h1 : (1 : ℝ) ≤ Θ ^ 3 := one_le_pow₀ hOneStrictBound_2
    have hb : 4 * (Θ ^ 2 * (u * Θ) + 8 * Θ ^ 2 * (2 * u) + u) ≤ 72 * Θ ^ 3 * u := by
      have e : Θ ^ 2 * (u * Θ) = Θ ^ 3 * u := by ring
      rw [e]
      nlinarith
    refine hb.trans ?_
    rw [huv]
    have e2 : 72 * Θ ^ 3 * ((Θ ^ a)⁻¹ * ((Θ ^ 3)⁻¹ * (Θ ^ 3)⁻¹)) =
        72 * (Θ ^ a)⁻¹ * (Θ ^ 3 * (Θ ^ 3)⁻¹) * (Θ ^ 3)⁻¹ := by ring
    rw [e2, hValuePos_47]
    nlinarith
  have hR : (Θ ^ a)⁻¹ / 10 ≤ Θ ^ (-A) * Real.sqrt M / 10 := by
    have hA : A ≤ (a : ℝ) := Nat.le_ceil A
    have h1 : (Θ ^ a)⁻¹ ≤ Θ ^ (-A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hFrameIdentity_4.le]
      exact Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by linarith)
    have hM1 : (1 : ℝ) ≤ M := le_trans (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) hr
    have h2 : (1 : ℝ) ≤ Real.sqrt M := Real.one_le_sqrt.2 hM1
    have h3 : (Θ ^ a)⁻¹ ≤ Θ ^ (-A) * Real.sqrt M :=
      le_trans h1 (le_mul_of_one_le_right (by positivity) h2)
    linarith
  have hsum : 4 * (((r : ℝ) + 1) * r * (ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt N) +
      8 * ((r : ℝ) + 1) * r * toFunToLex (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) + ResidueFamilyEstimates.oneInProof sc 5) ≤
      4 * (Θ ^ 2 * (u * Θ) + 8 * Θ ^ 2 * (2 * u) + u) := by linarith
  exact (hsum.trans hL).trans hR

end ArtinLSeries.RampProfiles.PowRpowInvNatCastInvLeCommTheory
