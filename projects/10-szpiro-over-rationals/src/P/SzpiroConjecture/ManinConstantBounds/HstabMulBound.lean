module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold

namespace CountableConditionCondition_2

open FormalMultilinearSeries in
theorem oneLeOfScalars {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) :
    1 ≤ (ofScalars ℂ c).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  lift r to NNReal using hr.ne_top
  have hq : ‖((r : ℝ) : ℂ)‖ < 1 := by simpa using hr
  have hq0Impl : ((r : ℝ) : ℂ) ≠ 0 := by simpa using hr0
  let τ : ℍ := ⟨Function.Periodic.invQParam 1 (r : ℝ),
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0Impl⟩
  have hτ : Function.Periodic.qParam 1 (τ : ℂ) = ((r : ℝ) : ℂ) :=
    Function.Periodic.qParam_right_inv one_ne_zero hq0Impl
  have hs := (hf τ).summable.norm
  rw [hτ] at hs
  apply le_radius_of_summable
  simpa [norm_mul, mul_comm, mul_left_comm, mul_assoc] using hs

open FormalMultilinearSeries in
theorem hasFPowerSeriesOnBallOfScalarsSum {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) :
    HasFPowerSeriesOnBall (ofScalarsSum c) (ofScalars ℂ c) 0 1 :=
  ((ofScalars ℂ c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le (oneLeOfScalars hf))).mono zero_lt_one
    (oneLeOfScalars hf)

open FormalMultilinearSeries in
theorem ofScalarsSumIdentity {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) (τ : ℍ) :
    ofScalarsSum c (Function.Periodic.qParam 1 τ) = f τ := by
  rw [ofScalars_sum_eq]
  simpa [smul_eq_mul] using (hf τ).tsum_eq

open FormalMultilinearSeries in
theorem iteratedDerivIdentity_7 {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) (n : ℕ) :
    iteratedDeriv n (ofScalarsSum c) 0 / n.factorial = c n := by
  have h1 := (hasFPowerSeriesOnBallOfScalarsSum hf).hasFPowerSeriesAt
  have h2 := h1.analyticAt.hasFPowerSeriesAt
  simpa using congr_arg (fun p ↦ FormalMultilinearSeries.coeff p n)
    (h2.eq_formalMultilinearSeries h1)

theorem powerSeriesIdentity_5 {φ ψ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (hψ : AnalyticAt ℂ ψ 0) :
    PowerSeries.mk (fun n ↦ iteratedDeriv n (φ * ψ) 0 / n.factorial) =
      PowerSeries.mk (fun n ↦ iteratedDeriv n φ 0 / n.factorial) *
        PowerSeries.mk (fun n ↦ iteratedDeriv n ψ 0 / n.factorial) := by
  ext n
  simp only [PowerSeries.coeff_mk, iteratedDeriv_mul hφ.contDiffAt hψ.contDiffAt,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

open FormalMultilinearSeries in
theorem ofScalarsSumAnalyticAt {b g : ℕ → ℤ} {f e : ℍ → ℂ} (hg0 : g 0 = 1)
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ))
    (he : ∀ τ : ℍ, HasSum (fun n ↦ (g n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (e τ)) :
    MeromorphicOnMetricCondition fun τ ↦ f τ / e τ := by
  set F := ofScalarsSum (E := ℂ) fun n ↦ (b n : ℂ)
  set G := ofScalarsSum (E := ℂ) fun n ↦ (g n : ℂ)
  have hF := hasFPowerSeriesOnBallOfScalarsSum hf
  have hG := hasFPowerSeriesOnBallOfScalarsSum he
  have hF0 : AnalyticAt ℂ F 0 := hF.analyticAt
  have hG0Impl : AnalyticAt ℂ G 0 := hG.analyticAt
  have mvPolynomialEval_42 : G 0 = 1 := by
    have h0 := iteratedDerivIdentity_7 he 0
    rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hg0, Int.cast_one] at h0
    exact h0
  have hDetIdentityDistinct : G 0 ≠ 0 := by rw [mvPolynomialEval_42]; exact one_ne_zero
  have hu0 : AnalyticAt ℂ (F / G) 0 := hF0.div hG0Impl hDetIdentityDistinct
  let BoundedDegreeCondition_3 : PowerSeries ℤ := PowerSeries.mk b
  let ContainsSpecialLinearPrimeCondition : PowerSeries ℤ := PowerSeries.mk g
  have hInvOfUnitEqPowerSeries : ContainsSpecialLinearPrimeCondition * ContainsSpecialLinearPrimeCondition.invOfUnit 1 = 1 := PowerSeries.mul_invOfUnit _ _ (by simp [ContainsSpecialLinearPrimeCondition, hg0])
  let A := PowerSeries.mk fun n ↦ iteratedDeriv n (F / G) 0 / n.factorial
  have hmul : F / G * G =ᶠ[nhds 0] F := by
    filter_upwards [hG0Impl.continuousAt.eventually_ne hDetIdentityDistinct] with q hq
    simp [div_mul_cancel₀ _ hq]
  have hBmap : PowerSeries.map (Int.castRingHom ℂ) BoundedDegreeCondition_3 =
      PowerSeries.mk fun n ↦ iteratedDeriv n (F / G * G) 0 / n.factorial := by
    ext n
    simp only [BoundedDegreeCondition_3, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
    rw [hmul.iteratedDeriv_eq n]
    exact (iteratedDerivIdentity_7 hf n).symm
  have hGEqMvPolynomial : PowerSeries.map (Int.castRingHom ℂ) ContainsSpecialLinearPrimeCondition =
      PowerSeries.mk fun n ↦ iteratedDeriv n G 0 / n.factorial := by
    ext n
    simp only [ContainsSpecialLinearPrimeCondition, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
    exact (iteratedDerivIdentity_7 he n).symm
  have hBA : PowerSeries.map (Int.castRingHom ℂ) BoundedDegreeCondition_3 =
      A * PowerSeries.map (Int.castRingHom ℂ) ContainsSpecialLinearPrimeCondition := by
    rw [hBmap, hGEqMvPolynomial, powerSeriesIdentity_5 hu0 hG0Impl]
  have hA : A = PowerSeries.map (Int.castRingHom ℂ) (BoundedDegreeCondition_3 * ContainsSpecialLinearPrimeCondition.invOfUnit 1) := by
    rw [map_mul, hBA, mul_assoc, ← map_mul, hInvOfUnitEqPowerSeries, map_one, mul_one]
  refine ⟨F / G, fun n ↦ PowerSeries.coeff n (BoundedDegreeCondition_3 * ContainsSpecialLinearPrimeCondition.invOfUnit 1), ?_, fun τ ↦ ?_, ?_⟩
  · have hball : Metric.ball (0 : ℂ) 1 ⊆ Metric.eball 0 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one]
    exact (show AnalyticOnNhd ℂ F (Metric.ball 0 1) from
      fun z hz ↦ hF.analyticAt_of_mem (hball hz)).meromorphicOn.div
      (show AnalyticOnNhd ℂ G (Metric.ball 0 1) from
        fun z hz ↦ hG.analyticAt_of_mem (hball hz)).meromorphicOn
  · simp [ofScalarsSumIdentity hf, ofScalarsSumIdentity he, F, G]
  · filter_upwards [hu0.hasFPowerSeriesAt.eventually_hasSum] with q hq
    have hc : ∀ n, iteratedDeriv n (F / G) 0 / n.factorial =
        ((PowerSeries.coeff n (BoundedDegreeCondition_3 * ContainsSpecialLinearPrimeCondition.invOfUnit 1) : ℤ) : ℂ) := fun n ↦ by
      have h := congr_arg (PowerSeries.coeff n) hA
      rw [PowerSeries.coeff_map] at h
      simpa [A] using h
    simpa [ofScalars_apply_eq, hc, mul_comm] using hq

theorem countableIdentity_8 {f : ℍ → ℂ} (hf : MDiff f) (hNeInProof : ∃ τ, f τ ≠ 0) :
    {τ | f τ = 0}.Countable := by
  have han : AnalyticOnNhd ℂ (f ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet
  rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_halfSpace_im_gt 0).isPreconnected with h | h
  · obtain ⟨τ, hτ⟩ := hNeInProof
    exact absurd (by simpa using h τ.im_pos) hτ
  · have hc : ({z | (f ∘ ofComplex) z = 0} ∩ {z : ℂ | 0 < z.im}).Countable :=
      (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
        (isDiscrete_of_codiscreteWithin h)
    refine (hc.preimage UpperHalfPlane.coe_injective).mono fun τ hτ ↦ ?_
    exact ⟨by simpa using hτ, τ.im_pos⟩

theorem mDiff_3 {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) : MDiff f := by
  have hF := hasFPowerSeriesOnBallOfScalarsSum hf
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun z ↦ FormalMultilinearSeries.ofScalarsSum c
    (Function.Periodic.qParam 1 z)) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos hz
    have hq' : Function.Periodic.qParam 1 z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one]
      simpa using hq
    refine ((hF.analyticAt_of_mem hq').differentiableAt.comp z ?_).differentiableWithinAt
    unfold Function.Periodic.qParam
    fun_prop
  · simpa [ofComplex_apply_of_im_pos hz] using
      (ofScalarsSumIdentity hf ⟨z, hz⟩).symm

theorem congrFunModularFormEq (f e : ℍ → ℂ) (γ : SL(2, ℤ)) (he : e ∣[(4 : ℤ)] γ = e) (τ : ℍ) :
    f (γ • τ) / e (γ • τ) = (f ∣[(4 : ℤ)] γ) τ / e τ := by
  have h := congr_fun he τ
  rw [ModularForm.SL_slash_apply] at h ⊢
  rw [← h, mul_div_mul_right _ _ (zpow_ne_zero _ (denom_ne_zero _ _))]

theorem hasSumEqArithmeticFunction (τ : ℍ) :
    HasSum (fun n ↦ ((if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ) : ℤ) : ℂ) *
      Function.Periodic.qParam 1 τ ^ n) (ModularForm.E₄ τ) := by
  set Γ := (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by simp [Γ]
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  convert ModularForm.hasSum_qExpansion ModularForm.E₄ one_pos hΓ τ using 3 with n
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) (by decide) n]
  split_ifs
  · simp
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
    push_cast
    norm_num

end CountableConditionCondition_2

open CountableConditionCondition_2 in
theorem hstabMulBound : CountableConditionCondition_2 := by
  rintro ⟨κ, hκ, hexpImpl⟩ hstab M hM
  obtain ⟨b, hb⟩ := hexpImpl M hM
  set mulBoundInProof_3 := zMODEisensteinSeries M
  have hMonoIdentity_4 : ∀ γ : SL(2, ℤ), ⇑ModularForm.E₄ ∣[(4 : ℤ)] γ = ModularForm.E₄ := fun γ ↦ by
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn ModularForm.E₄ _ ⟨γ, rfl⟩
  have hsmulImpl : ∀ (γ : SL(2, ℤ)) (τ : ℍ), κ * mulBoundInProof_3 (γ • τ) / ModularForm.E₄ (γ • τ) =
      κ * (mulBoundInProof_3 ∣[(4 : ℤ)] γ) τ / ModularForm.E₄ τ := fun γ τ ↦ by
    rw [congrFunModularFormEq (fun τ ↦ κ * mulBoundInProof_3 τ) _ γ (hMonoIdentity_4 γ) τ]
    simp [ModularForm.SL_slash_apply, mul_assoc]
  have hOneLeMul_6 : MDiff mulBoundInProof_3 := by
    have h := (mdifferentiable_const (c := κ⁻¹)).mul (mDiff_3 hb)
    convert h using 1
    funext τ
    simp [hκ]
  refine ⟨fun τ ↦ κ * mulBoundInProof_3 τ / ModularForm.E₄ τ,
    ofScalarsSumAnalyticAt (by simp) hb hasSumEqArithmeticFunction, fun γ hγ τ ↦ ?_, fun γ hγ hγ' ↦ ?_⟩
  · have hγs : mulBoundInProof_3 ∣[(4 : ℤ)] γ = mulBoundInProof_3 := (hstab M hM γ).mpr (Or.inl hγ)
    beta_reduce
    rw [hsmulImpl, hγs]
  · have hNeInProof : mulBoundInProof_3 ∣[(4 : ℤ)] γ ≠ mulBoundInProof_3 := fun h ↦ ((hstab M hM γ).mp h).elim hγ hγ'
    have h₁ := countableIdentity_8 (ModularFormClass.holo ModularForm.E₄) (by
      by_contra! h
      exact EisensteinSeries.E_ne_zero (k := 4) (by norm_num) (by decide)
        (ModularForm.ext h))
    have h₂ := countableIdentity_8 (f := mulBoundInProof_3 ∣[(4 : ℤ)] γ - mulBoundInProof_3)
      ((show MDiff (mulBoundInProof_3 ∣[(4 : ℤ)] γ) by
        rw [ModularForm.SL_slash]; exact hOneLeMul_6.slash _ _).sub hOneLeMul_6) (by
        by_contra! h
        exact hNeInProof (funext fun τ ↦ sub_eq_zero.mp (h τ)))
    refine (h₁.union h₂).mono fun τ hτ ↦ ?_
    by_cases h0 : ModularForm.E₄ τ = 0
    · exact Or.inl h0
    · refine Or.inr (sub_eq_zero.mpr ?_)
      have hτ' : κ * (mulBoundInProof_3 ∣[(4 : ℤ)] γ) τ / ModularForm.E₄ τ = κ * mulBoundInProof_3 τ / ModularForm.E₄ τ := by
        simpa only [Set.mem_ofPred_eq, hsmulImpl] using hτ
      exact mul_left_cancel₀ hκ ((div_left_inj' h0).mp hτ')

end Corollaries
