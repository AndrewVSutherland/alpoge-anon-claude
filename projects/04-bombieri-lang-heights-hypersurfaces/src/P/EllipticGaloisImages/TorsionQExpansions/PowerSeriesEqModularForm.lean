module
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeries2
public import P.EllipticGaloisImages.ModularPolynomials.QExpansionEqZ

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real Filter Topology ModularForm
open scoped MatrixGroups Manifold

private noncomputable def periodicQParam_5 (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 1 τ / discriminant τ

private lemma periodicQParamEqEtaQ_2 (τ : ℍ) : periodicQParam_5 τ = (∏' n, (1 - eta_q n τ) ^ 24)⁻¹ := by
  have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [periodicQParam_5, discriminant_eq_q_prod, div_mul_eq_div_div, div_self hq, one_div]

private lemma tendstoPeriodicQParam : Tendsto periodicQParam_5 atImInfty (𝓝 1) := by
  have h := tendsto_atImInfty_tprod_one_sub_eta_q_pow.inv₀ one_ne_zero
  rw [inv_one] at h
  exact h.congr fun τ ↦ (periodicQParamEqEtaQ_2 τ).symm

private lemma periodicQParamIdentity_2 (τ : ℍ) : periodicQParam_5 ((1 : ℝ) +ᵥ τ) = periodicQParam_5 τ := by
  have hΔ := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
    one_mem_strictPeriods_SL
  rw [CuspForm.coe_discriminant] at hΔ
  have hq : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    simp [Function.Periodic.qParam, mul_add, Complex.exp_add, UpperHalfPlane.coe_vadd]
  simp only [periodicQParam_5, hq, hΔ]

private lemma mDiffPeriodicQParam_2 : MDiff periodicQParam_5 := by
  have hq : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (Function.Periodic.differentiable_qParam (h := 1)).differentiableOn.congr
      fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]
  exact hq.div (ModularFormClass.holo CuspForm.discriminant) discriminant_ne_zero

private lemma analyticAtCuspFunction_8 : AnalyticAt ℂ (cuspFunction 1 periodicQParam_5) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (UpperHalfPlane.periodic_comp_ofComplex periodicQParamIdentity_2) mDiffPeriodicQParam_2
    (tendstoPeriodicQParam.isBigO_one ℝ)

private lemma hasSumQExpansion_2 (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 periodicQParam_5).coeff m * Function.Periodic.qParam 1 τ ^ m)
      (periodicQParam_5 τ) := by
  simpa using UpperHalfPlane.hasSum_qExpansion one_pos
    (UpperHalfPlane.periodic_comp_ofComplex periodicQParamIdentity_2) mDiffPeriodicQParam_2
    (tendstoPeriodicQParam.isBigO_one ℝ) τ

private lemma analyticAtCuspFunction_7 : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

private lemma qExpansionEqPowerSeries_8 :
    qExpansion 1 periodicQParam_5 * qExpansion 1 discriminant = PowerSeries.X := by
  rw [← UpperHalfPlane.qExpansion_mul analyticAtCuspFunction_8
    analyticAtCuspFunction_7]
  have han : AnalyticAt ℂ (cuspFunction 1 (periodicQParam_5 * discriminant)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul analyticAtCuspFunction_8.continuousAt
      analyticAtCuspFunction_7.continuousAt]
    exact analyticAtCuspFunction_8.mul analyticAtCuspFunction_7
  have hsum : ∀ τ : ℍ, HasSum (fun m ↦ (PowerSeries.X : PowerSeries ℂ).coeff m •
      Function.Periodic.qParam 1 τ ^ m) ((periodicQParam_5 * discriminant) τ) := by
    intro τ
    have hvalImpl : (periodicQParam_5 * discriminant) τ = Function.Periodic.qParam 1 τ := by
      simp only [Pi.mul_apply, periodicQParam_5]
      field_simp [discriminant_ne_zero τ]
    rw [hvalImpl]
    convert hasSum_single (f := fun m ↦ (PowerSeries.X : PowerSeries ℂ).coeff m •
      Function.Periodic.qParam 1 τ ^ m) 1 fun m hm ↦ by simp [PowerSeries.coeff_X, hm] using 1
    simp
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (periodicQParam_5 * discriminant))
      (.ofScalars ℂ fun m ↦ (qExpansion 1 (periodicQParam_5 * discriminant)).coeff m) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa using congr_arg (FormalMultilinearSeries.coeff · m) (h2.eq_formalMultilinearSeries h1)

private lemma qExpansionEqZero_4 : (qExpansion 1 discriminant).coeff 0 = 0 := by
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos analyticAtCuspFunction_7
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL)]
  exact discriminant_isZeroAtImInfty.valueAtInfty_eq_zero

private lemma powerSeriesEqHasSum : ∃ e : PowerSeries ℤ, PowerSeries.constantCoeff e = 1 ∧
    ∀ τ : ℍ, HasSum (fun m ↦ (e.coeff m : ℂ) * Function.Periodic.qParam 1 τ ^ m) (periodicQParam_5 τ) := by
  choose totalDegreeEqElim hDistStrictBound using qExpansionEqZ
  set D : PowerSeries ℤ := PowerSeries.mk fun n ↦ totalDegreeEqElim (n + 1) with hD
  have hd1Impl : totalDegreeEqElim 1 = 1 := by
    have h := discriminant_qExpansion_coeff_one
    rw [hDistStrictBound] at h
    exact_mod_cast h
  have hD0 : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by simp [hD, hd1Impl]
  set e : PowerSeries ℤ := PowerSeries.invOfUnit D 1 with he
  let φ := PowerSeries.map (Int.castRingHom ℂ)
  have hQExpansionEqPowerSeries : qExpansion 1 discriminant = PowerSeries.X * φ D := by
    ext n
    rcases n with _ | n
    · simp [qExpansionEqZero_4]
    · simp [PowerSeries.coeff_succ_X_mul, φ, hD, hDistStrictBound]
  have hA : qExpansion 1 periodicQParam_5 = φ e := by
    have h1 := qExpansionEqPowerSeries_8
    rw [hQExpansionEqPowerSeries] at h1
    have h1Impl : qExpansion 1 periodicQParam_5 * φ D = 1 :=
      mul_left_cancel₀ PowerSeries.X_ne_zero (by linear_combination h1)
    have h2 : φ e * φ D = 1 := by
      rw [← map_mul, mul_comm, he, PowerSeries.mul_invOfUnit D 1 hD0, map_one]
    have hMvPolynomialEqAlgebraMap_2 : φ D ≠ 0 := fun h ↦ by
      have := congrArg (fun p ↦ p.coeff 0) h
      simp [φ, hD, hd1Impl] at this
    exact mul_right_cancel₀ hMvPolynomialEqAlgebraMap_2 (h1Impl.trans h2.symm)
  refine ⟨e, by simp [he], fun τ ↦ ?_⟩
  simpa [hA, φ] using hasSumQExpansion_2 τ

private lemma periodicIdentity_2 (p : ℕ) (hp : 0 < p) (z : ℂ) :
    Function.Periodic.qParam p z ^ p = Function.Periodic.qParam 1 z := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem powerSeriesEqModularForm (p : ℕ) (hp : 0 < p) :
    ∃ d : PowerSeries ℤ, PowerSeries.constantCoeff d = 1 ∧
      HasSumPowerSeriesCondition p p (fun τ => (ModularForm.discriminant τ)⁻¹)
        (PowerSeries.map (Int.castRingHom ℂ) d) := by
  obtain ⟨e, he0, he⟩ := powerSeriesEqHasSum
  refine ⟨PowerSeries.mk fun n ↦ if p ∣ n then e.coeff (n / p) else 0, by simpa using he0,
    fun τ ↦ ?_⟩
  have hT := periodicIdentity_2 p hp τ
  have hinj : Function.Injective (fun m : ℕ ↦ p * m) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left hp h
  rw [← hinj.hasSum_iff]
  · convert he τ using 1
    · ext m
      simp [pow_mul, hT, Nat.mul_div_cancel_left _ hp]
    · rw [hT, periodicQParam_5, div_eq_mul_inv]
  · intro n hn
    have hnd : ¬ p ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    simp [hnd]

end Corollaries
