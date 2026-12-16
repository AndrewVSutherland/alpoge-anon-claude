module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries

@[expose] public section

noncomputable section

namespace ArtinLSeries.FullImpl.SysMeasurableSumTheory.RpowLeRpowOfNonposSqrtLeLeftTheory

open ZeroFreeHalfPlane

theorem rangeBound_5 {A C₀ etaleCoordinates C c m κ : ℕ} (hC : C = 2 * (A + C₀ + etaleCoordinates + 10)) (hc : 3 ^ 8 * (A + C₀ + 10) ≤ c)
    {sc : UltrafilterTendstoAtTopRepData} {Θ ε : ℝ} (hΘ : 100 ≤ Θ) (hPowBound_3 : Θ ^ c ≤ sc.T) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ)
    (hκ : 1 ≤ κ) :
    ((C₀ : ℝ) * ((etaleCoordinates : ℝ) * (m : ℝ) ^ 3 * √ε + ResidueFamilyEstimates.oneInProof sc 5 + ResidueFamilyEstimates.oneInProof sc 5 + ResidueFamilyEstimates.oneInProof sc 7) *
        √(Fintype.card (ArtinLSeries.CoefficientNets.ArtinLSeriesCarrier_2 Unit κ m) : ℝ) + 2 * ResidueFamilyEstimates.oneInProof sc 6) / √(κ : ℝ) ≤ Θ ^ (-(A : ℝ)) := by
  subst hC
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hClosedBallMembership : (0 : ℝ) < Θ ^ A := pow_pos hFrameIdentity_4 _
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Θ ^ C₀ := one_le_pow₀ hOneStrictBound_2
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le (pow_pos hFrameIdentity_4 _) hPowBound_3
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hOneStrictBound_2) hPowBound_3
  have hnatImpl : ∀ x : ℕ, (x : ℝ) ≤ Θ ^ x := by
    intro x
    induction x with
    | zero => simp
    | succ k ih =>
      have h1 : (1 : ℝ) ≤ Θ ^ k := one_le_pow₀ hOneStrictBound_2
      have h2 : 100 * Θ ^ k ≤ Θ ^ k * Θ := by nlinarith
      push_cast
      rw [pow_succ]
      nlinarith
  have hA : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg hFrameIdentity_4.le, Real.rpow_natCast]
  have hs : √ε = (Θ ^ A * Θ ^ C₀ * Θ ^ etaleCoordinates * Θ ^ 10)⁻¹ := by
    rw [hε, Real.sqrt_eq_rpow, ← Real.rpow_mul hFrameIdentity_4.le]
    rw [show (-(((2 * (A + C₀ + etaleCoordinates + 10) : ℕ) : ℝ)) * (1 / 2 : ℝ)) = -(((A + C₀ + etaleCoordinates + 10 : ℕ)) : ℝ) by
      push_cast; ring]
    rw [Real.rpow_neg hFrameIdentity_4.le, Real.rpow_natCast]
    congr 1
    ring
  have hs0 : 0 ≤ √ε := Real.sqrt_nonneg _
  have hErrBound : ∀ j ≤ 7, ResidueFamilyEstimates.oneInProof sc j ≤ (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ := by
    intro j hj
    unfold ResidueFamilyEstimates.oneInProof
    have hc' : (3 : ℝ) ^ 8 * ((A : ℝ) + C₀ + 10) ≤ c := by exact_mod_cast hc
    have hA0Impl : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have hC0Impl : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
    have pointsInProof_16 : (0 : ℝ) ≤ (1 / 3) ^ 7 := by positivity
    calc sc.T ^ (-((1 / 3 : ℝ) ^ j)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 7)) := by
          apply Real.rpow_le_rpow_of_exponent_le coefficientNormInProof
          have : (1 / 3 : ℝ) ^ 7 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          linarith
      _ ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 7)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hFrameIdentity_4 _) hPowBound_3 (by linarith)
      _ = Θ ^ ((c : ℝ) * (-((1 / 3 : ℝ) ^ 7))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4.le]
      _ ≤ Θ ^ (-(((A + C₀ + 10 : ℕ)) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2
          push_cast
          norm_num at hc' ⊢
          linarith
      _ = (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ := by
          rw [Real.rpow_neg hFrameIdentity_4.le, Real.rpow_natCast]
          congr 1
          ring
  have hE0 : ∀ j, 0 ≤ ResidueFamilyEstimates.oneInProof sc j := fun j => Real.rpow_nonneg hT0Impl.le _
  have hcard : (Fintype.card (ArtinLSeries.CoefficientNets.ArtinLSeriesCarrier_2 Unit κ m) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by
    simp [ArtinLSeries.CoefficientNets.ArtinLSeriesCarrier_2, Fintype.card_prod]
  have hK1 : (1 : ℝ) ≤ √(κ : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hκ
  have hK0 : (0 : ℝ) < √(κ : ℝ) := by linarith
  have hR0Impl : (0 : ℝ) ≤ √((m : ℝ) + 1) := Real.sqrt_nonneg _
  have hR : √((m : ℝ) + 1) ≤ Θ := by
    rw [Real.sqrt_le_left hFrameIdentity_4.le]
    nlinarith
  rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), hA]
  set K := √(κ : ℝ) with hLogIdentity_4
  set R := √((m : ℝ) + 1) with hSubmoduleConditionEqMaxSubmodule
  set e5 := ResidueFamilyEstimates.oneInProof sc 5
  set e6 := ResidueFamilyEstimates.oneInProof sc 6
  set e7Impl := ResidueFamilyEstimates.oneInProof sc 7
  set E := (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ with hBallIdentity_2
  have hExpIdentity_6 : e5 ≤ E := hErrBound 5 (by norm_num)
  have hValueNonneg_40 : e6 ≤ E := hErrBound 6 (by norm_num)
  have hValueNonneg_56 : e7Impl ≤ E := hErrBound 7 (by norm_num)
  have he : e5 + e5 + e7Impl ≤ 3 * E := by linarith
  have hLe_109 : 0 ≤ e6 := hE0 6
  have hAlgebraMapNeRatFunc : 0 ≤ E := by positivity
  have hConjIdentity : (C₀ : ℝ) * etaleCoordinates * (m : ℝ) ^ 3 * √ε * R ≤ Θ ^ C₀ * Θ ^ etaleCoordinates * Θ ^ 3 * √ε * Θ := by
    have h3 : (m : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 3
    have := hnatImpl C₀
    have := hnatImpl etaleCoordinates
    gcongr
  have hEtaleCoordinatesEqPow : Θ ^ C₀ * Θ ^ etaleCoordinates * Θ ^ 3 * √ε * Θ = (Θ ^ A * Θ ^ 6)⁻¹ := by
    rw [hs]
    field_simp
  have hPowEqBy_277 : (C₀ : ℝ) * (e5 + e5 + e7Impl) * R ≤ Θ ^ C₀ * (3 * E) * Θ := by
    have hC := hnatImpl C₀
    have h5 : 0 ≤ e5 := hE0 5
    have h7 : 0 ≤ e7Impl := hE0 7
    have hb : 0 ≤ Θ ^ C₀ * (3 * E) := mul_nonneg (by positivity) (by linarith)
    exact mul_le_mul (mul_le_mul hC he (by linarith) (by positivity)) hR hR0Impl hb
  have hsum : (C₀ : ℝ) * (etaleCoordinates * (m : ℝ) ^ 3 * √ε + e5 + e5 + e7Impl) * R + 2 * e6 ≤ (Θ ^ A)⁻¹ := by
    have hsplit : (C₀ : ℝ) * (etaleCoordinates * (m : ℝ) ^ 3 * √ε + e5 + e5 + e7Impl) * R =
        (C₀ : ℝ) * etaleCoordinates * (m : ℝ) ^ 3 * √ε * R + (C₀ : ℝ) * (e5 + e5 + e7Impl) * R := by ring
    have h10Impl : Θ ^ 4 + 3 * Θ + 2 ≤ Θ ^ 10 := by
      have h4 : Θ ≤ Θ ^ 4 := by
        calc Θ = Θ ^ 1 := (pow_one Θ).symm
          _ ≤ Θ ^ 4 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
      have h6Impl : 100 ≤ Θ ^ 6 := by
        calc (100 : ℝ) ≤ Θ := hΘ
          _ = Θ ^ 1 := (pow_one Θ).symm
          _ ≤ Θ ^ 6 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
      have hLe_16 : 100 * Θ ^ 4 ≤ Θ ^ 6 * Θ ^ 4 :=
        mul_le_mul_of_nonneg_right h6Impl (by positivity)
      have : Θ ^ 10 = Θ ^ 6 * Θ ^ 4 := by ring
      nlinarith
    have hfin : (Θ ^ A * Θ ^ 6)⁻¹ + Θ ^ C₀ * (3 * E) * Θ + 2 * E ≤ (Θ ^ A)⁻¹ := by
      have hY0Impl : (0 : ℝ) < Θ ^ C₀ := by positivity
      calc (Θ ^ A * Θ ^ 6)⁻¹ + Θ ^ C₀ * (3 * E) * Θ + 2 * E
          = (Θ ^ 4 * Θ ^ C₀ + 3 * Θ * Θ ^ C₀ + 2) / (Θ ^ A * Θ ^ C₀ * Θ ^ 10) := by
            rw [hBallIdentity_2]
            field_simp
        _ ≤ (Θ ^ C₀ * Θ ^ 10) / (Θ ^ A * Θ ^ C₀ * Θ ^ 10) := by
            gcongr
            nlinarith [mul_le_mul_of_nonneg_left h10Impl hY0Impl.le]
        _ = (Θ ^ A)⁻¹ := by
            field_simp
    rw [hsplit]
    linarith
  rw [div_le_iff₀ hK0]
  have hkeyImpl : (C₀ : ℝ) * (etaleCoordinates * (m : ℝ) ^ 3 * √ε + e5 + e5 + e7Impl) * (K * R) + 2 * e6 ≤
      ((C₀ : ℝ) * (etaleCoordinates * (m : ℝ) ^ 3 * √ε + e5 + e5 + e7Impl) * R + 2 * e6) * K := by
    nlinarith [mul_nonneg hLe_109 (sub_nonneg.2 hK1)]
  calc _ ≤ _ := hkeyImpl
    _ ≤ (Θ ^ A)⁻¹ * K := mul_le_mul_of_nonneg_right hsum hK0.le

end ArtinLSeries.FullImpl.SysMeasurableSumTheory.RpowLeRpowOfNonposSqrtLeLeftTheory

end
