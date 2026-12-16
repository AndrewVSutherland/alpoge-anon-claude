module
public import P.SerreUniformityBounds.WeierstrassPFunction.FoundationsLemmas

@[expose] public section

namespace Corollaries

open PowerSeries Complex Filter Topology

theorem analyticAtEqDeriv {g R M : ℂ → ℂ} {τ₀ ζ : ℂ} {e : ℕ} (he : 0 < e)
    (hζ : IsPrimitiveRoot ζ e) (hg : AnalyticAt ℂ g τ₀) (hg0 : g τ₀ = 0) (hg1 : deriv g τ₀ ≠ 0)
    (hR : AnalyticAt ℂ R τ₀) (hR0Impl : R τ₀ = τ₀) (hM : AnalyticAt ℂ M τ₀) (hM0Impl : M τ₀ = τ₀)
    (hMulBound_24 : ∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) (primeCondition_23 : ∀ᶠ τ in 𝓝 τ₀, R (M τ) = M (R τ)) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ deriv ψ 0 = deriv M τ₀ ^ e ∧
      ∀ᶠ τ in 𝓝 τ₀, g (M τ) ^ e = ψ (g τ ^ e) := by
  classical
  have : NeZero e := ⟨he.ne'⟩
  have he0 : e ≠ 0 := he.ne'
  set t := hg.hasStrictDerivAt.localInverse _ _ _ hg1 with adicAbvAddLeMax_2
  have ht0Impl : t 0 = τ₀ := by
    have h1 : t (g τ₀) = τ₀ := HasStrictFDerivAt.localInverse_apply_image ..
    rwa [hg0] at h1
  have htA : AnalyticAt ℂ t 0 := by
    have h1 := hg.analyticAt_localInverse hg1
    rwa [hg0] at h1
  have hleft : ∀ᶠ x in 𝓝 τ₀, t (g x) = x := hg.hasStrictDerivAt.eventually_left_inverse hg1
  have hright : ∀ᶠ v in 𝓝 (0 : ℂ), g (t v) = v := by
    have h1 := hg.hasStrictDerivAt.eventually_right_inverse hg1
    rwa [hg0] at h1
  have htd : HasDerivAt t (deriv g τ₀)⁻¹ 0 := by
    have h1 := (hg.hasStrictDerivAt.to_localInverse hg1).hasDerivAt
    rwa [hg0] at h1
  have htc : Tendsto t (𝓝 0) (𝓝 τ₀) := by
    have h1 := htd.continuousAt.tendsto
    rwa [ht0Impl] at h1
  have hValuationEqBy : Tendsto (fun v ↦ R (t v)) (𝓝 0) (𝓝 τ₀) := by
    have h1 := hR.continuousAt.tendsto.comp htc
    rwa [hR0Impl] at h1
  have flipCondition_12 : Tendsto (fun v ↦ M (t v)) (𝓝 0) (𝓝 τ₀) := by
    have h1 := hM.continuousAt.tendsto.comp htc
    rwa [hM0Impl] at h1
  set h : ℂ → ℂ := fun v ↦ g (M (t v)) with hHEqSum
  have submoduleSubfield_5 : AnalyticAt ℂ h 0 :=
    hg.comp_of_eq (hM.comp_of_eq htA ht0Impl) (by simp [ht0Impl, hM0Impl])
  have listHeightLog : h 0 = 0 := by simp [hHEqSum, ht0Impl, hM0Impl, hg0]
  have hNatDegreeEqPolynomial : HasDerivAt h (deriv M τ₀) 0 := by
    have hMdImpl : HasDerivAt M (deriv M τ₀) (t 0) := by
      rw [ht0Impl]; exact hM.differentiableAt.hasDerivAt
    have hgd : HasDerivAt g (deriv g τ₀) (M (t 0)) := by
      rw [ht0Impl, hM0Impl]; exact hg.differentiableAt.hasDerivAt
    have h1 := hgd.comp 0 (hMdImpl.comp 0 htd)
    have h2 : deriv g τ₀ * (deriv M τ₀ * (deriv g τ₀)⁻¹) = deriv M τ₀ := by
      rw [mul_left_comm, mul_inv_cancel₀ hg1, mul_one]
    rw [h2] at h1
    exact h1
  have logHeightLeFinrank : ∀ᶠ v in 𝓝 (0 : ℂ), AnalyticAt ℂ h v ∧ h (ζ * v) = ζ * h v := by
    filter_upwards [submoduleSubfield_5.eventually_analyticAt, hright, htc.eventually hMulBound_24, hValuationEqBy.eventually hleft,
      htc.eventually primeCondition_23, flipCondition_12.eventually hMulBound_24] with v h1 h2 h3 h4 h5 h6Impl
    refine ⟨h1, ?_⟩
    have h7 : ζ * v = g (R (t v)) := by rw [h3, h2]
    simp only [hHEqSum]
    rw [h7, h4, ← h5, h6Impl]
  obtain ⟨δ, hδ, hLe_2⟩ := Metric.eventually_nhds_iff.1 logHeightLeFinrank
  have hball : ∀ v : ℂ, ‖v‖ < δ → AnalyticAt ℂ h v ∧ h (ζ * v) = ζ * h v := fun v hvImpl ↦
    hLe_2 (by simpa [dist_zero_right] using hvImpl)
  have hIsPrimitiveRootEqPowOfCoprime : ‖ζ‖ = 1 := hζ.norm'_eq_one he0
  have hpowImpl : ∀ k : ℕ, ∀ v : ℂ, ‖v‖ < δ → h (ζ ^ k * v) = ζ ^ k * h v := by
    intro k
    induction k with
    | zero => intro v _; simp
    | succ k ih =>
      intro v hvImpl
      have hk : ‖ζ ^ k * v‖ < δ := by simpa [norm_mul, norm_pow, hIsPrimitiveRootEqPowOfCoprime] using hvImpl
      rw [pow_succ', mul_assoc, (hball _ hk).2, ih v hvImpl, mul_assoc]
  have oneLeExpExp : ∀ w r : ℂ, ‖w‖ < δ → ‖r‖ < δ → w ^ e = r ^ e → h w ^ e = h r ^ e := by
    intro w r hw hr hwr
    by_cases hr0 : r = 0
    · subst hr0
      have : w = 0 := by simpa [zero_pow he0, pow_eq_zero_iff he0] using hwr
      rw [this]
    · have h1 : (w / r) ^ e = 1 := by rw [div_pow, hwr, div_self (pow_ne_zero _ hr0)]
      obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one h1
      have h2 : w = ζ ^ k * r := by rw [hk, div_mul_cancel₀ _ hr0]
      rw [h2, hpowImpl k r hr, mul_pow, ← pow_mul, mul_comm k e, pow_mul, hζ.pow_eq_one, one_pow,
        one_mul]
  have hnorm : ∀ w r : ℂ, w ^ e = r ^ e → ‖w‖ = ‖r‖ := by
    intro w r hwr
    have h1 : ‖w‖ ^ e = ‖r‖ ^ e := by rw [← norm_pow, ← norm_pow, hwr]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) he0).1 h1
  have hcp : ∀ z : ℂ, (z ^ ((e : ℂ)⁻¹)) ^ e = z := fun z ↦ Complex.cpow_nat_inv_pow z he0
  set ψ : ℂ → ℂ := fun z ↦ h (z ^ ((e : ℂ)⁻¹)) ^ e with coeffsInProof
  have incInProof_3 : ∀ z w : ℂ, ‖w‖ < δ → w ^ e = z → ψ z = h w ^ e := by
    intro z w hw hwz
    have h1 : (z ^ ((e : ℂ)⁻¹)) ^ e = w ^ e := by rw [hcp, hwz]
    have h2 : ‖z ^ ((e : ℂ)⁻¹)‖ < δ := by rw [hnorm _ _ h1]; exact hw
    exact oneLeExpExp _ _ h2 hw h1
  have finsuppSingle_53 : ∀ z w : ℂ, ‖z‖ < δ ^ e → w ^ e = z → ‖w‖ < δ := by
    intro z w hz hwz
    have h1 : ‖w‖ ^ e < δ ^ e := by rw [← norm_pow, hwz]; exact hz
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hδ.le he0).1 h1
  have finsuppSingle_54 : ψ 0 = 0 := by
    simp [coeffsInProof, Complex.zero_cpow (inv_ne_zero (Nat.cast_ne_zero.2 he0)), listHeightLog, zero_pow he0]
  have hEvalIdentity_3 : 0 < δ ^ e := pow_pos hδ e
  have hdiff : ∀ z₀ : ℂ, z₀ ≠ 0 → ‖z₀‖ < δ ^ e → DifferentiableAt ℂ ψ z₀ := by
    intro z₀ hz₀ hasStrictDerivAtInProof
    set c := z₀ ^ ((e : ℂ)⁻¹) with submoduleInProof_696
    have hwe : ∀ z : ℂ, (c * (z / z₀) ^ ((e : ℂ)⁻¹)) ^ e = z := by
      intro z
      rw [mul_pow, hcp, hcp, mul_div_cancel₀ _ hz₀]
    have hEqImpl : ψ =ᶠ[𝓝 z₀] fun z ↦ h (c * (z / z₀) ^ ((e : ℂ)⁻¹)) ^ e := by
      have hopen : IsOpen {z : ℂ | ‖z‖ < δ ^ e} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hasStrictDerivAtInProof] with z hz
      exact incInProof_3 z _ (finsuppSingle_53 z _ hz (hwe z)) (hwe z)
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hEqImpl
    have hc1 : c * (z₀ / z₀) ^ ((e : ℂ)⁻¹) = c := by simp [div_self hz₀]
    have hSumLeMul : ‖c‖ < δ := finsuppSingle_53 z₀ c hasStrictDerivAtInProof (hcp z₀)
    have hContDiffOnIdentity : DifferentiableAt ℂ h (c * (z₀ / z₀) ^ ((e : ℂ)⁻¹)) := by
      rw [hc1]; exact (hball c hSumLeMul).1.differentiableAt
    have hw : DifferentiableAt ℂ (fun z ↦ c * (z / z₀) ^ ((e : ℂ)⁻¹)) z₀ := by
      refine DifferentiableAt.const_mul ?_ c
      refine (differentiableAt_id.div_const z₀).cpow (differentiableAt_const _) ?_
      simp [div_self hz₀]
    exact (hContDiffOnIdentity.comp z₀ hw).pow e
  have hTendstoEqBy_13 : Tendsto (fun z : ℂ ↦ z ^ ((e : ℂ)⁻¹)) (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨ε ^ e, pow_pos hε e, fun z hz ↦ ?_⟩
    rw [dist_zero_right] at hz ⊢
    have h1 : ‖z ^ ((e : ℂ)⁻¹)‖ ^ e < ε ^ e := by rw [← norm_pow, hcp]; exact hz
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le he0).1 h1
  have hcont : ContinuousAt ψ 0 := by
    have h1 := (submoduleSubfield_5.continuousAt.tendsto.comp hTendstoEqBy_13).pow e
    rw [ContinuousAt, finsuppSingle_54]
    rw [listHeightLog, zero_pow he0] at h1
    exact h1
  have hpEq : AnalyticAt ℂ ψ 0 := by
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hcont
    have hopen : IsOpen {z : ℂ | ‖z‖ < δ ^ e} := isOpen_lt continuous_norm continuous_const
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simpa using hEvalIdentity_3)),
      self_mem_nhdsWithin] with z hz hz0Impl
    exact hdiff z hz0Impl hz
  refine ⟨ψ, hpEq, finsuppSingle_54, ?_, ?_⟩
  ·
    have hA := (hasDerivAt_iff_tendsto_slope.1 hpEq.differentiableAt.hasDerivAt)
    have hB := (hasDerivAt_iff_tendsto_slope.1 hNatDegreeEqPolynomial).pow e
    have hpe : Tendsto (fun v : ℂ ↦ v ^ e) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 := ((continuous_pow e).tendsto (0 : ℂ)).mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
        rwa [zero_pow he0] at h1
      · filter_upwards [self_mem_nhdsWithin] with v hvImpl
        exact pow_ne_zero _ hvImpl
    have hA' := hA.comp hpe
    refine tendsto_nhds_unique (hA'.congr' ?_) hB
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with v hvImpl
    have hv' : ‖v‖ < δ := by simpa using hvImpl
    simp only [Function.comp_apply, slope_def_field, incInProof_3 _ v hv' rfl, finsuppSingle_54, listHeightLog, sub_zero, div_pow]
  ·
    have hgt : Tendsto g (𝓝 τ₀) (𝓝 0) := by
      have h1 := hg.continuousAt.tendsto
      rwa [hg0] at h1
    filter_upwards [hleft, hgt.eventually (Metric.ball_mem_nhds (0 : ℂ) hδ)] with τ h1 h2
    have h2' : ‖g τ‖ < δ := by simpa using h2
    rw [incInProof_3 _ (g τ) h2' rfl]
    simp only [hHEqSum, h1]

end Corollaries
