module
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition2

@[expose] public section

namespace Corollaries

open PowerSeries Filter Topology

private theorem powerSeriesEqFactorial (f : ℂ → ℂ) (n : ℕ) :
    coeff n (powerSeries_3 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [powerSeries_3, coeff_mk]

private theorem powerSeriesIdentity_38 {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    powerSeries_3 f = powerSeries_3 g := by
  ext n
  rw [powerSeriesEqFactorial, powerSeriesEqFactorial, h.iteratedDeriv_eq n]

private theorem powerSeriesIdentity_7 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    powerSeries_3 (fun s ↦ f s + g s) = powerSeries_3 f + powerSeries_3 g := by
  ext n
  rw [map_add, powerSeriesEqFactorial, powerSeriesEqFactorial, powerSeriesEqFactorial,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private theorem powerSeriesIdentity_24 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    powerSeries_3 (fun s ↦ f s - g s) = powerSeries_3 f - powerSeries_3 g := by
  ext n
  rw [map_sub, powerSeriesEqFactorial, powerSeriesEqFactorial, powerSeriesEqFactorial,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

private theorem powerSeriesIdentity_5 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    powerSeries_3 (fun s ↦ f s * g s) = powerSeries_3 f * powerSeries_3 g := by
  ext n
  rw [powerSeriesEqFactorial, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [powerSeriesEqFactorial, powerSeriesEqFactorial]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

private theorem powerSeriesIdentity_19 (c : ℂ) : powerSeries_3 (fun _ ↦ c) = C c := by
  ext n
  rw [powerSeriesEqFactorial, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

private theorem fIdentity_26 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : powerSeries_3 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [powerSeriesEqFactorial, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← Complex.taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

private theorem powerSeriesIdentity_29 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    powerSeries_3 (fun s ↦ f s ^ n) = powerSeries_3 f ^ n := by
  induction n with
  | zero => simpa using powerSeriesIdentity_19 1
  | succ n ih =>
    simp only [pow_succ]
    rw [powerSeriesIdentity_5 (by fun_prop) hf, ih]

private theorem powerSeriesEqX : powerSeries_3 (fun s ↦ s) = X := by
  ext n
  rw [powerSeriesEqFactorial, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp


private theorem analyticAtEqPolynomial {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (Q : Polynomial ℂ) :
    AnalyticAt ℂ (fun t ↦ Q.eval (u t)) 0 ∧
      powerSeries_3 (fun t ↦ Q.eval (u t)) = Polynomial.aeval (powerSeries_3 u) Q := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, map_add]
    exact ⟨hP.1.add hQ.1, by rw [powerSeriesIdentity_7 hP.1 hQ.1, hP.2, hQ.2]⟩
  | monomial k a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial, PowerSeries.algebraMap_eq]
    have hk : AnalyticAt ℂ (fun t ↦ u t ^ k) 0 := hu.pow k
    refine ⟨analyticAt_const.mul hk, ?_⟩
    rw [powerSeriesIdentity_5 (f := fun _ ↦ a) analyticAt_const hk, powerSeriesIdentity_19,
      powerSeriesIdentity_29 hu]

private theorem coeffIdentity_300 (P : Polynomial ℂ) (n : ℕ) :
    coeff n (Polynomial.aeval (X : ℂ⟦X⟧) P) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, PowerSeries.algebraMap_eq,
      coeff_C_mul_X_pow]
    split_ifs <;> simp_all

private theorem coeffEqAnalyticAt {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (μ : ℕ) :
    ∃ (P : Polynomial ℂ) (h : ℂ → ℂ), (∀ n, μ ≤ n → P.coeff n = 0) ∧ AnalyticAt ℂ h 0 ∧
      ∀ w, ψ w = P.eval w + w ^ μ * h w := by
  induction μ with
  | zero => exact ⟨0, ψ, fun n _ ↦ by simp, hψ, fun w ↦ by simp⟩
  | succ μ ih =>
    obtain ⟨P, h, hP, hh, hSubalgebraIdentity_7⟩ := ih
    obtain ⟨q, hq⟩ := hh
    refine ⟨P + Polynomial.C (h 0) * Polynomial.X ^ μ, dslope h 0, fun n hn ↦ ?_,
      ⟨_, hq.has_fpower_series_dslope_fslope⟩, fun w ↦ ?_⟩
    · rw [Polynomial.coeff_add, hP n (by omega), Polynomial.coeff_C_mul_X_pow]
      simp [show n ≠ μ by omega]
    · have hd := sub_smul_dslope h 0 w
      rw [sub_zero, smul_eq_mul] at hd
      rw [hSubalgebraIdentity_7 w, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, pow_succ]
      linear_combination (-(w ^ μ)) * hd

private theorem powerSeriesEqMvPolynomial_2 {U : ℂ⟦X⟧} (hU : constantCoeff U = 0) (Q : Polynomial ℂ) :
    constantCoeff (Polynomial.aeval U Q) = Q.coeff 0 := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, hU, Polynomial.coeff_monomial,
      PowerSeries.algebraMap_eq, constantCoeff_C]
    rcases k with _ | k <;> simp

private theorem dEqZero_28 {U : ℂ⟦X⟧} (hU : U ≠ 0) (hU0Impl : constantCoeff U = 0)
    {D : Polynomial ℂ} {μ : ℕ} (hD : ∀ n, μ ≤ n → D.coeff n = 0)
    (hdvd : U ^ μ ∣ Polynomial.aeval U D) : D = 0 := by
  by_contra hNeInProof
  set k := D.natTrailingDegree
  have hk : D.coeff k ≠ 0 := by
    rw [← Polynomial.trailingCoeff]
    exact mt Polynomial.trailingCoeff_eq_zero.mp hNeInProof
  have hMemFilterIdentity_5 : k < μ := by
    by_contra h
    exact hk (hD k (by omega))
  obtain ⟨D', hD'⟩ : Polynomial.X ^ k ∣ D := Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h0 : D'.coeff 0 ≠ 0 := by
    have := Polynomial.coeff_X_pow_mul D' k 0
    rw [zero_add, ← hD'] at this
    rwa [← this]
  obtain ⟨w, hw⟩ := hdvd
  rw [hD', map_mul, map_pow, Polynomial.aeval_X,
    show μ = k + (μ - k) by omega, pow_add, mul_assoc] at hw
  have hw' := mul_left_cancel₀ (pow_ne_zero k hU) hw
  have := congrArg constantCoeff hw'
  rw [powerSeriesEqMvPolynomial_2 hU0Impl, map_mul, map_pow, hU0Impl, zero_pow (by omega), zero_mul] at this
  exact h0 this

theorem analyticAtAnalyticAtConst_2 : AnalyticAtPowerSeriesCondition := by
  intro j₀ F G ψ φ hF hG hψ hG0Impl hDetIdentityDistinct coeffTrunc hφ
  set u : ℂ → ℂ := fun t ↦ G t - j₀ with starProjectionInProof
  have hu : AnalyticAt ℂ u 0 := hG.sub analyticAt_const
  have hU : powerSeries_3 u = powerSeries_3 G - C j₀ := by
    rw [starProjectionInProof, powerSeriesIdentity_24 hG analyticAt_const, powerSeriesIdentity_19]
  have hU0Impl : constantCoeff (powerSeries_3 u) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, powerSeriesEqFactorial]
    simp [starProjectionInProof, hG0Impl]
  have hUne : powerSeries_3 u ≠ 0 := by
    intro h
    have hz := fIdentity_26 hu h
    obtain ⟨t, ht, ht'⟩ := ((hz.filter_mono nhdsWithin_le_nhds).and hDetIdentityDistinct).exists
    exact ht' (sub_eq_zero.mp ht)
  have hu0 : u 0 = 0 := by simp [starProjectionInProof, hG0Impl]
  have key : ∀ μ, trunc μ (powerSeries_3 ψ) = trunc μ φ := by
    intro μ
    obtain ⟨P, h, hP, hh, hSubalgebraIdentity_7⟩ := coeffEqAnalyticAt hψ μ
    have logHeightInProof_13 : AnalyticAt ℂ (fun t ↦ h (u t)) 0 := by
      rw [← hu0] at hh
      exact hh.comp hu
    have hAsIdealIff := analyticAtEqPolynomial hu P
    have hAnalyticAtIdIdentity := analyticAtEqPolynomial (u := fun s ↦ s) analyticAt_id P
    have hAnalyticAtIdIdentity_2 := analyticAtEqPolynomial (u := fun s ↦ s) analyticAt_id
      (Polynomial.X ^ μ)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X,
      powerSeriesEqX] at hAnalyticAtIdIdentity_2
    rw [powerSeriesEqX] at hAnalyticAtIdIdentity
    have hGenEqBy : AnalyticAt ℂ (fun t ↦ u t ^ μ) 0 := hu.pow μ
    have htrunc : trunc μ (powerSeries_3 ψ) = P := by
      have hs : powerSeries_3 ψ = Polynomial.aeval (X : ℂ⟦X⟧) P + X ^ μ * powerSeries_3 h := by
        have hfunImpl : ψ = fun w ↦ P.eval w + w ^ μ * h w := funext hSubalgebraIdentity_7
        rw [hfunImpl, powerSeriesIdentity_7 (f := fun w ↦ P.eval w) (g := fun w ↦ w ^ μ * h w) hAnalyticAtIdIdentity.1
          (hAnalyticAtIdIdentity_2.1.mul hh), powerSeriesIdentity_5 (f := fun w ↦ w ^ μ) hAnalyticAtIdIdentity_2.1 hh, hAnalyticAtIdIdentity.2,
          hAnalyticAtIdIdentity_2.2]
      ext n
      rw [coeff_trunc, hs]
      split_ifs with hn
      · rw [map_add, coeffIdentity_300, coeff_X_pow_mul']
        simp [show ¬ μ ≤ n by omega]
      · exact (hP n (by omega)).symm
    have hcomp : powerSeries_3 F - C j₀ - Polynomial.aeval (powerSeries_3 u) P =
        powerSeries_3 u ^ μ * powerSeries_3 (fun t ↦ h (u t)) := by
      have logHeightLeFinrank : F =ᶠ[𝓝 0] fun t ↦ j₀ + (P.eval (u t) + u t ^ μ * h (u t)) := by
        filter_upwards [coeffTrunc] with t ht
        rw [ht, hSubalgebraIdentity_7]
      have hAevalEqPow := analyticAtEqPolynomial hu (Polynomial.X ^ μ)
      simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X] at hAevalEqPow
      rw [powerSeriesIdentity_38 logHeightLeFinrank,
        powerSeriesIdentity_7 (f := fun _ ↦ j₀) (g := fun t ↦ P.eval (u t) + u t ^ μ * h (u t))
          analyticAt_const (hAsIdealIff.1.add (hGenEqBy.mul logHeightInProof_13)),
        powerSeriesIdentity_7 (f := fun t ↦ P.eval (u t)) (g := fun t ↦ u t ^ μ * h (u t)) hAsIdealIff.1
          (hGenEqBy.mul logHeightInProof_13),
        powerSeriesIdentity_5 (f := fun t ↦ u t ^ μ) hGenEqBy logHeightInProof_13, powerSeriesIdentity_19,
        hAsIdealIff.2, hAevalEqPow.2]
      ring
    obtain ⟨g, hg⟩ := hφ μ
    rw [← hU] at hg
    have hD : powerSeries_3 u ^ μ ∣
        Polynomial.aeval (powerSeries_3 u) (trunc μ (powerSeries_3 ψ) - trunc μ φ) := by
      refine ⟨g - powerSeries_3 (fun t ↦ h (u t)), ?_⟩
      rw [htrunc, map_sub, mul_sub, ← hg, ← hcomp]
      ring
    have hz := dEqZero_28 hUne hU0Impl (D := trunc μ (powerSeries_3 ψ) - trunc μ φ)
      (μ := μ) (fun n hn ↦ by
        rw [Polynomial.coeff_sub, coeff_trunc, coeff_trunc]
        simp [show ¬ n < μ by omega]) hD
    exact sub_eq_zero.mp hz
  ext n
  have hn := congrArg (fun P : Polynomial ℂ ↦ P.coeff n) (key (n + 1))
  simp only [coeff_trunc, Nat.lt_add_one, ↓reduceIte] at hn
  exact hn.symm

end Corollaries
