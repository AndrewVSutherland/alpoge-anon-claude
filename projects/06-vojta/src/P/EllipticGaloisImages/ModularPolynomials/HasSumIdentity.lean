module

public import P.EllipticGaloisImages.ModularPolynomials.Discriminant
public import P.EllipticGaloisImages.ModularPolynomials.QExpansionEqZ2
public import P.EllipticGaloisImages.ModularPolynomials.QExpansionEqZ

@[expose] public section

open UpperHalfPlane Filter Topology EisensteinSeries
open scoped MatrixGroups Manifold

noncomputable section

namespace ModularForm

private def periodicQParam_6 (τ : ℍ) : ℂ := Function.Periodic.qParam 1 τ * discriminantInProof_2 τ

private lemma periodicQParamEqEtaQ (τ : ℍ) : periodicQParam_6 τ = E₄ τ ^ 3 / ∏' n, (1 - eta_q n τ) ^ 24 := by
  have hP : ∏' n, (1 - eta_q n τ) ^ 24 ≠ 0 := by
    have := discriminant_ne_zero τ
    rw [discriminant_eq_q_prod] at this
    exact right_ne_zero_of_mul this
  have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [periodicQParam_6, discriminantInProof_2, discriminant_eq_q_prod]
  field_simp

private lemma tendstoPeriodicQParam_2 : Tendsto periodicQParam_6 atImInfty (𝓝 1) := by
  have hE : Tendsto (fun τ : ℍ ↦ E₄ τ) atImInfty (𝓝 1) := by
    have h := ModularFormClass.tendsto_atImInfty E₄ one_pos one_mem_strictPeriods_SL
    rwa [E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  have h := (hE.pow 3).div tendsto_atImInfty_tprod_one_sub_eta_q_pow one_ne_zero
  rw [one_pow, div_one] at h
  exact h.congr fun τ ↦ (periodicQParamEqEtaQ τ).symm

private lemma periodicQParamIdentity_5 (τ : ℍ) : periodicQParam_6 ((1 : ℝ) +ᵥ τ) = periodicQParam_6 τ := by
  have hE := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods E₄ τ one_mem_strictPeriods_SL
  have hΔ := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
    one_mem_strictPeriods_SL
  rw [CuspForm.coe_discriminant] at hΔ
  have hq : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    simp [Function.Periodic.qParam, mul_add, Complex.exp_add, UpperHalfPlane.coe_vadd]
  simp only [periodicQParam_6, discriminantInProof_2, hq, hE, hΔ]

private lemma mDiffPeriodicQParam : MDiff periodicQParam_6 := by
  have hq : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (Function.Periodic.differentiable_qParam (h := 1)).differentiableOn.congr
      fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]
  exact hq.mul (((ModularFormClass.holo E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) discriminant_ne_zero)

private lemma analyticAtCuspFunction_9 : AnalyticAt ℂ (cuspFunction 1 periodicQParam_6) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (UpperHalfPlane.periodic_comp_ofComplex periodicQParamIdentity_5) mDiffPeriodicQParam
    (tendstoPeriodicQParam_2.isBigO_one ℝ)

private lemma hasSumQExpansion_3 (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 periodicQParam_6).coeff m * Function.Periodic.qParam 1 τ ^ m)
      (periodicQParam_6 τ) := by
  simpa using UpperHalfPlane.hasSum_qExpansion one_pos
    (UpperHalfPlane.periodic_comp_ofComplex periodicQParamIdentity_5) mDiffPeriodicQParam
    (tendstoPeriodicQParam_2.isBigO_one ℝ) τ

private lemma analyticAtCuspFunction_6 :
    AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

private lemma qExpansionEqPowerSeries_6 :
    qExpansion 1 periodicQParam_6 * qExpansion 1 discriminant = PowerSeries.X * qExpansion 1 E₄ ^ 3 := by
  rw [← UpperHalfPlane.qExpansion_mul analyticAtCuspFunction_9
    analyticAtCuspFunction_6]
  have han : AnalyticAt ℂ (cuspFunction 1 (periodicQParam_6 * discriminant)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul analyticAtCuspFunction_9.continuousAt
      analyticAtCuspFunction_6.continuousAt]
    exact analyticAtCuspFunction_9.mul analyticAtCuspFunction_6
  have hsum : ∀ τ : ℍ, HasSum (fun m ↦ (PowerSeries.X * qExpansion 1 E₄ ^ 3).coeff m •
      Function.Periodic.qParam 1 τ ^ m) ((periodicQParam_6 * discriminant) τ) := by
    intro τ
    have hE := ModularForm.hasSum_qExpansion (E₄.pow 3) one_pos one_mem_strictPeriods_SL τ
    rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, coe_pow] at hE
    have hvalImpl : (periodicQParam_6 * discriminant) τ = Function.Periodic.qParam 1 τ * E₄ τ ^ 3 := by
      simp only [Pi.mul_apply, periodicQParam_6, discriminantInProof_2]
      field_simp [discriminant_ne_zero τ]
    rw [hvalImpl, ← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_succ_X_mul, smul_eq_mul]
    convert hE.mul_left (Function.Periodic.qParam 1 τ) using 1
    · ext m
      ring
    · simp
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (periodicQParam_6 * discriminant))
      (.ofScalars ℂ fun m ↦ (qExpansion 1 (periodicQParam_6 * discriminant)).coeff m) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa using congr_arg (FormalMultilinearSeries.coeff · m) (h2.eq_formalMultilinearSeries h1)

private lemma qExpansionEqZero_3 : (qExpansion 1 discriminant).coeff 0 = 0 := by
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos analyticAtCuspFunction_6
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL)]
  exact discriminant_isZeroAtImInfty.valueAtInfty_eq_zero

private lemma qExpansionIdentity_10 : (qExpansion 1 E₄).coeff 2 = 2160 := by
  have hσ : ArithmeticFunction.sigma 3 2 = 9 := by decide
  norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, show bernoulli 4 = -1 / 30 by decide +kernel, hσ]

private lemma qExpansionIdentity_3 : (qExpansion 1 E₆).coeff 2 = -16632 := by
  have hσ : ArithmeticFunction.sigma 5 2 = 33 := by decide
  norm_num [E_qExpansion_coeff _ ⟨3, rfl⟩, show bernoulli 6 = 1 / 42 by decide +kernel, hσ]

private lemma qExpansionIdentity_8 : (qExpansion 1 discriminant).coeff 2 = -24 := by
  have hfunImpl : ((ModularForm.mcast (by decide) (E₄.pow 3) -
      ModularForm.mcast (by decide) (E₆.pow 2) : ModularForm 𝒮ℒ 12) : ℍ → ℂ) =
      (1728 : ℂ) • ⇑CuspForm.discriminant := by
    ext τ
    simp only [FunLike.coe_sub, coe_mcast, coe_pow, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply,
      smul_eq_mul, CuspForm.coe_discriminant, discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hq := congrArg (fun f ↦ (qExpansion 1 f).coeff 2) hfunImpl
  simp only [FunLike.coe_sub, coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    CuspForm.coe_discriminant, UpperHalfPlane.qExpansion_smul analyticAtCuspFunction_6,
    PowerSeries.coeff_smul, smul_eq_mul] at hq
  norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨3, rfl⟩,
    E₄_qExpansion_coeff_one, E₆_qExpansion_coeff_one, qExpansionIdentity_10,
    qExpansionIdentity_3] at hq
  linear_combination -hq / 1728

theorem hasSumIdentity :
    ∃ c : ℕ → ℤ, c 0 = 1 ∧ c 1 = 744 ∧ ∀ τ : ℍ,
      HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
        (Function.Periodic.qParam 1 τ * discriminantInProof_2 τ) := by
  choose totalDegreeEqElim hDistStrictBound using qExpansionEqZ
  choose ez hValueEqZero_24 using qExpansionEqZ_2
  set D : PowerSeries ℤ := PowerSeries.mk fun n ↦ totalDegreeEqElim (n + 1) with hD
  set E : PowerSeries ℤ := PowerSeries.mk ez with hBallIdentity_2
  have hd1Impl : totalDegreeEqElim 1 = 1 := by
    have h := discriminant_qExpansion_coeff_one
    rw [hDistStrictBound] at h
    exact_mod_cast h
  have hd2Impl : totalDegreeEqElim 2 = -24 := by
    have h := qExpansionIdentity_8
    rw [hDistStrictBound] at h
    exact_mod_cast h
  have he0 : ez 0 = 1 := by
    have h := E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
    rw [hValueEqZero_24] at h
    exact_mod_cast h
  have he1 : ez 1 = 240 := by
    have h := E₄_qExpansion_coeff_one
    rw [hValueEqZero_24] at h
    exact_mod_cast h
  have hD0 : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by
    simp [hD, hd1Impl]
  set C : PowerSeries ℤ := E ^ 3 * PowerSeries.invOfUnit D 1 with hC
  have hCD : C * D = E ^ 3 := by
    rw [hC, mul_assoc, mul_comm (PowerSeries.invOfUnit D 1), PowerSeries.mul_invOfUnit D 1 hD0,
      mul_one]
  let φ := PowerSeries.map (Int.castRingHom ℂ)
  have hEEqAlgebraMap : φ E = qExpansion 1 E₄ := by
    ext n
    simp [φ, hBallIdentity_2, hValueEqZero_24]
  have hQExpansionEqPowerSeries : qExpansion 1 discriminant = PowerSeries.X * φ D := by
    ext n
    rcases n with _ | n
    · simp [qExpansionEqZero_3]
    · simp [PowerSeries.coeff_succ_X_mul, φ, hD, hDistStrictBound]
  have hA : qExpansion 1 periodicQParam_6 = φ C := by
    have h1 := qExpansionEqPowerSeries_6
    rw [hQExpansionEqPowerSeries, ← hEEqAlgebraMap] at h1
    have h2 : φ C * φ D = φ E ^ 3 := by rw [← map_mul, hCD, map_pow]
    have hMvPolynomialEqAlgebraMap_2 : φ D ≠ 0 := fun h ↦ by
      have := congrArg (fun p ↦ p.coeff 0) h
      simp [φ, hD, hd1Impl] at this
    refine mul_right_cancel₀ hMvPolynomialEqAlgebraMap_2 (mul_left_cancel₀ PowerSeries.X_ne_zero ?_)
    rw [h2]
    linear_combination h1
  have hc0 : C.coeff 0 = 1 := by
    have h := congrArg (fun p ↦ p.coeff 0) hCD
    simpa [PowerSeries.coeff_mul, pow_succ, hD, hBallIdentity_2, hd1Impl, he0] using h
  refine ⟨fun n ↦ C.coeff n, hc0, ?_, fun τ ↦ ?_⟩
  · have h := congrArg (fun p ↦ p.coeff 1) hCD
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, pow_succ, hD, hBallIdentity_2, hd1Impl, hd2Impl,
      he0, he1, hc0] at h
    linarith
  · simpa [periodicQParam_6, hA, φ] using hasSumQExpansion_3 τ

end ModularForm
