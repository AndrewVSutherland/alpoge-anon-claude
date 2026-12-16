module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiExp
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IntegrableOnGtRexp

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology Set Nat
open ZeroFreeHalfPlane.BddMulAEStronglyMeasurableTheory

theorem integrableOnIff_2 {u : ℝ → ℝ} {s : Set ℝ} :
    IntegrableOn (fun t => (u t : ℂ)) s ↔ IntegrableOn u s :=
  ⟨fun h => by simpa using h.re, fun h => h.ofReal⟩

theorem powIdentity_922 {R : Type*} [CommRing R] (r t : R) (n : ℕ) :
    (-r) ^ n * (-t) ^ n = (r * t) ^ n := by
  rw [← mul_pow, neg_mul_neg]

theorem integrableOnGtRexp_6 {f : ℝ → ℝ} {σ σ' : ℝ} (hle : σ ≤ σ')
    (h : IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ => f t * rexp (-σ' * t)) (Ioi 0) := by
  have hc : Continuous (fun t : ℝ => rexp ((σ - σ') * t)) := by fun_prop
  have hm : AEStronglyMeasurable (fun t : ℝ => f t * rexp (-σ' * t))
      (volume.restrict (Ioi 0)) := by
    refine (h.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine Integrable.mono h hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)

theorem integrableOnGtRexp_3 {f : ℝ → ℝ} {F : ℂ → ℂ} {σ₀ σ₁ σ₂ t₀ : ℝ}
    (h₁₂ : σ₁ < σ₂)
    (hpos : ∀ t ≥ t₀, 0 ≤ f t)
    (hint : ∀ σ : ℝ, σ₁ < σ → IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Set.Ioi 0))
    (hF : ∀ σ : ℝ, σ₀ < σ → σ < σ₂ → AnalyticAt ℂ F σ)
    (fderivInProof_20 : ∀ σ : ℝ, σ₁ < σ → σ < σ₂ →
      F σ = ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-(σ : ℂ) * t)) :
    ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Set.Ioi 0) := by
  intro σ algebraMapInProof_146
  by_contra ballInProof_13
  set S : Set ℝ := {τ | IntegrableOn (fun t : ℝ => f t * rexp (-τ * t)) (Ioi 0)} with hS
  have hbelow : ∀ τ ∈ S, σ < τ := fun τ hτ => by
    by_contra h
    exact ballInProof_13 (integrableOnGtRexp_6 (not_lt.1 h) hτ)
  have hNeInProof : S.Nonempty := ⟨σ₁ + 1, hint _ (by linarith)⟩
  have hbdd : BddBelow S := ⟨σ, fun τ hτ => (hbelow τ hτ).le⟩
  set σs := sInf S with sInfInProof_3
  have sizedInProof_31 : σ ≤ σs := le_csInf hNeInProof (fun τ hτ => (hbelow τ hτ).le)
  have hgt : ∀ τ : ℝ, σs < τ → τ ∈ S := fun τ hτ => by
    obtain ⟨τ', hSiegelIdentity_2, hτ'⟩ := exists_lt_of_csInf_lt hNeInProof hτ
    exact integrableOnGtRexp_6 hτ'.le hSiegelIdentity_2
  have hByIdentity_724 : σs ≤ σ₁ := by
    by_contra h
    have hmem : (σ₁ + σs) / 2 ∈ S := hint _ (by linarith)
    have := csInf_le hbdd hmem
    linarith
  have hLtOfLeOfLtIdentity_16 : σs < σ₂ := lt_of_le_of_lt hByIdentity_724 h₁₂
  set g : ℝ → ℂ := fun t => (f t : ℂ) with finitePlaceLog_9
  have hgint : ∀ τ : ℝ, σs < τ →
      IntegrableOn (fun t : ℝ => g t * Complex.exp (-(τ : ℂ) * t)) (Ioi 0) := fun τ hτ => by
    have hc : (fun t : ℝ => g t * Complex.exp (-(τ : ℂ) * t)) =
        fun t => ((f t * rexp (-τ * t) : ℝ) : ℂ) := by
      funext t
      simp only [finitePlaceLog_9]
      push_cast
      ring_nf
    rw [hc]
    exact integrableOnIff_2.2 (hgt τ hτ)
  have hAnalyticAtEqAnalyticAtConst : AnalyticOnNhd ℂ (ioiExp g) {s : ℂ | σs < s.re} :=
    (differentiableOnStrictBound hgint).analyticOnNhd (isOpenStrictBound σs)
  have hAnalyticAtIdentity_15 : ∀ x : ℝ, AnalyticAt ℝ (fun y : ℝ => (y : ℂ)) x := fun x => by
    rw [show (fun y : ℝ => (y : ℂ)) = ⇑Complex.ofRealCLM from
      funext fun y => (Complex.ofRealCLM_apply y).symm]
    exact Complex.ofRealCLM.analyticAt x
  have hRealEqTrue : ∀ x : ℝ, σs < x → x < σ₂ → F x = ioiExp g x := by
    have h1 : AnalyticOnNhd ℝ (fun x : ℝ => F x) (Ioo σs σ₂) := fun x hx =>
      ((hF x (by linarith [hx.1]) hx.2).restrictScalars (𝕜 := ℝ)).comp (hAnalyticAtIdentity_15 x)
    have h2 : AnalyticOnNhd ℝ (fun x : ℝ => ioiExp g x) (Ioo σs σ₂) := fun x hx =>
      ((hAnalyticAtEqAnalyticAtConst (x : ℂ) (by simpa using hx.1)).restrictScalars (𝕜 := ℝ)).comp (hAnalyticAtIdentity_15 x)
    have hx₀ : (σ₁ + σ₂) / 2 ∈ Ioo σs σ₂ := ⟨by linarith, by linarith⟩
    have logHeightLeFinrank : (fun x : ℝ => F x) =ᶠ[𝓝 ((σ₁ + σ₂) / 2)] (fun x : ℝ => ioiExp g x) := by
      filter_upwards [Ioo_mem_nhds (show σ₁ < (σ₁ + σ₂) / 2 by linarith)
        (show (σ₁ + σ₂) / 2 < σ₂ by linarith)] with x hx
      exact fderivInProof_20 x hx.1 hx.2
    intro x hx hx'
    exact h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_Ioo hx₀ logHeightLeFinrank ⟨hx, hx'⟩
  obtain ⟨η₁, hη₁, hExistsBallAnalyticOnNhd⟩ := (hF σs (by linarith) hLtOfLeOfLtIdentity_16).exists_ball_analyticOnNhd
  set η : ℝ := min η₁ (σ₂ - σs) with habInProof
  have hη : 0 < η := lt_min hη₁ (by linarith)
  have hAnalyticOnNhdIdentity_11 : AnalyticOnNhd ℂ F (Metric.ball (σs : ℂ) η) :=
    hExistsBallAnalyticOnNhd.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hSubEqMinLeRight : η ≤ σ₂ - σs := min_le_right _ _
  set a : ℝ := σs + η / 4 with mvPowerSeriesSlice
  set r : ℝ := 3 * η / 8 with aevalCoeff_6
  have ha : σs < a := by rw [mvPowerSeriesSlice]; linarith
  have hr : 0 < r := by rw [aevalCoeff_6]; positivity
  have hRexp_2 : a < σ₂ := by rw [mvPowerSeriesSlice]; linarith
  have hFa : AnalyticAt ℂ F (a : ℂ) := hF a (by linarith) hRexp_2
  have lamInProof_78 : AnalyticAt ℂ (ioiExp g) (a : ℂ) := hAnalyticAtEqAnalyticAtConst (a : ℂ) (by simpa using ha)
  have hFEqIoiExp : F =ᶠ[𝓝 (a : ℂ)] ioiExp g := by
    refine (hFa.frequently_eq_iff_eventually_eq lamInProof_78).1 ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] a) (𝓝[≠] (a : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx =>
          Set.mem_compl_singleton_iff.2
            (Complex.ofReal_injective.ne (ne_of_gt (show a < x from hx))))
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hRexp_2] with x hx
    exact hRealEqTrue x (lt_trans ha hx.1) hx.2
  have hMetricEqBy_2 : Metric.ball (a : ℂ) (η / 2) ⊆ Metric.ball (σs : ℂ) η := by
    apply Metric.ball_subset_ball'
    have hd : dist (a : ℂ) (σs : ℂ) = η / 4 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      rw [mvPowerSeriesSlice]
      ring
    rw [hd]
    linarith
  have hdiff : DifferentiableOn ℂ F (Metric.ball (a : ℂ) (η / 2)) :=
    (hAnalyticOnNhdIdentity_11.mono hMetricEqBy_2).differentiableOn
  have hz : ((a - r : ℝ) : ℂ) ∈ Metric.ball (a : ℂ) (η / 2) := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show a - r - a = -r by ring, abs_neg, abs_of_pos hr, aevalCoeff_6]
    linarith
  have hT := Complex.hasSum_taylorSeries_on_ball hdiff hz
  have hIntegrableOn : ∀ n : ℕ, ∀ τ : ℝ, σs < τ → IntegrableOn
      (fun t : ℝ => ((-(t : ℂ)) ^ n * g t) * Complex.exp (-(τ : ℂ) * t)) (Ioi 0) := by
    intro n
    induction n with
    | zero => intro τ hτ; simpa using hgint τ hτ
    | succ n ih =>
      intro τ hτ
      exact IntegrableOn.congr_fun (integrableOnStrictBound ih τ hτ) (fun t _ => by ring)
        measurableSet_Ioi
  have hIntegrableOnEqBy_10 : ∀ n : ℕ, IntegrableOn (fun t : ℝ => t ^ n * (f t * rexp (-a * t))) (Ioi 0) := by
    intro n
    refine Integrable.mono (hIntegrableOn n a ha)
      ((by fun_prop : Continuous fun t : ℝ => t ^ n).aestronglyMeasurable.mul
        (hgt a ha).aestronglyMeasurable) (ae_of_all _ fun t => le_of_eq ?_)
    simp [finitePlaceLog_9, norm_mul, norm_pow, Complex.norm_exp]
    ring
  have hRexp_3 : ∀ u : ℝ → ℝ,
      (((∫ t in Ioi (0 : ℝ), u t) : ℝ) : ℂ) = ∫ t in Ioi (0 : ℝ), ((u t : ℝ) : ℂ) :=
    fun u => integral_ofReal.symm
  have htermImpl : ∀ n : ℕ, (n ! : ℂ)⁻¹ • (((a - r : ℝ) : ℂ) - (a : ℂ)) ^ n •
      iteratedDeriv n F (a : ℂ) =
      (((∫ t in Ioi (0 : ℝ), (r * t) ^ n / (n ! : ℝ) * (f t * rexp (-a * t))) : ℝ) : ℂ) := by
    intro n
    rw [hFEqIoiExp.iteratedDeriv_eq n, integrableOnEqIoiExp n hgint (by simpa using ha), ioiExp,
      smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul, hRexp_3]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [finitePlaceLog_9]
    push_cast
    rw [← powIdentity_922 (r : ℂ) (t : ℂ) n]
    ring
  have hSumMemUniv : HasSum (fun n : ℕ =>
      (((∫ t in Ioi (0 : ℝ), (r * t) ^ n / (n ! : ℝ) * (f t * rexp (-a * t))) : ℝ) : ℂ))
      (F ((a - r : ℝ) : ℂ)) := by
    convert hT using 1
    funext n
    exact (htermImpl n).symm
  have hSummableOfRealIdentity := Complex.summable_ofReal.1 hSumMemUniv.summable
  have hint' : a - r ∈ S := integrableOnGtRexp_5 hr.le (le_max_right t₀ 0)
    (fun t ht => hpos t (le_trans (le_max_left _ _) ht.le)) hIntegrableOnEqBy_10 hSummableOfRealIdentity
  have hle := csInf_le hbdd hint'
  rw [← sInfInProof_3, mvPowerSeriesSlice, aevalCoeff_6] at hle
  linarith

end ZeroFreeHalfPlane
