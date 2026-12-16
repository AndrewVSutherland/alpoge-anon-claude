module
public import P.SerreUniformityBounds.WeierstrassPFunction.FoundationsLemmas

@[expose] public section

namespace Corollaries

open PowerSeries Complex Filter Topology

private theorem powerSeriesEqFactorial (f : ℂ → ℂ) (n : ℕ) :
    coeff n (powerSeries_3 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [powerSeries_3, coeff_mk]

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

private theorem powerSeriesEqX : powerSeries_3 (fun s ↦ s) = X := by
  ext n
  rw [powerSeriesEqFactorial, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

private theorem powerSeriesIdentity_29 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    powerSeries_3 (fun s ↦ f s ^ n) = powerSeries_3 f ^ n := by
  induction n with
  | zero => simpa using powerSeriesIdentity_19 1
  | succ n ih =>
    simp only [pow_succ]
    rw [powerSeriesIdentity_5 (by fun_prop) hf, ih]

private theorem powerSeriesIdentity_76 (f : ℂ → ℂ) :
    powerSeries_3 (deriv f) = d⁄dX (powerSeries_3 f) := by
  ext n
  rw [coeff_derivative, powerSeriesEqFactorial, powerSeriesEqFactorial, ← iteratedDeriv_succ',
    Nat.factorial_succ]
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  field_simp

private theorem powerSeriesEqZero_4 {f : ℂ → ℂ} (h : f =ᶠ[𝓝 0] 0) :
    powerSeries_3 f = 0 := by
  ext n
  rw [powerSeriesEqFactorial, h.iteratedDeriv_eq n, map_zero]
  simp [show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl]

private theorem fIdentity_26 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : powerSeries_3 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [powerSeriesEqFactorial, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

theorem powerSeries_20 {j₀ u : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (h0 : ψ 0 = 0)
    (h1 : deriv ψ 0 = u) (hDerivEqMul : ∀ᶠ s in 𝓝 0, derivInProof j₀ ψ s = 0) :
    PowerSeriesCoeffCondition j₀ u (powerSeries_3 ψ) := by
  have d1 : AnalyticAt ℂ (deriv ψ) 0 := hψ.deriv
  have d2 : AnalyticAt ℂ (deriv (deriv ψ)) 0 := d1.deriv
  have d3 : AnalyticAt ℂ (deriv (deriv (deriv ψ))) 0 := d2.deriv
  have hT : powerSeries_3 (derivInProof j₀ ψ) = 0 := powerSeriesEqZero_4 hDerivEqMul
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, powerSeriesEqFactorial]
    simp [h0]
  · rw [powerSeriesEqFactorial]
    simp [h1]
  · intro x y hx hy
    subst hx hy
    rw [← sub_eq_zero, ← hT]
    symm
    change powerSeries_3 (fun s ↦ derivInProof j₀ ψ s) = _
    simp only [derivInProof]
    repeat (first | rw [powerSeriesIdentity_24] | rw [powerSeriesIdentity_7] | rw [powerSeriesIdentity_5] |
      rw [powerSeriesIdentity_29] | rw [powerSeriesIdentity_19] | rw [powerSeriesEqX] |
      rw [powerSeriesIdentity_76])
    all_goals try fun_prop
    simp only [map_ofNat]

private theorem analyticAtEqMvPolynomial {j₀ : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    (A : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun s ↦ MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A) 0 ∧
      powerSeries_3 (fun s ↦ MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A) =
        MvPolynomial.aeval ![C j₀ + X, C j₀ + powerSeries_3 ψ] A := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.aeval_C]
    exact ⟨analyticAt_const, by rw [powerSeriesIdentity_19]; rfl⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1, by rw [powerSeriesIdentity_7 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      refine ⟨hp.1.mul (by fun_prop), ?_⟩
      have hx : powerSeries_3 (fun s ↦ j₀ + s) = C j₀ + X :=
        (powerSeriesIdentity_7 analyticAt_const analyticAt_id).trans
          (by rw [powerSeriesIdentity_19]; exact congrArg (C j₀ + ·) powerSeriesEqX)
      rw [powerSeriesIdentity_5 hp.1 (by fun_prop), hp.2, hx]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ⟨hp.1.mul (by fun_prop), ?_⟩
      have hy : powerSeries_3 (fun s ↦ j₀ + ψ s) = C j₀ + powerSeries_3 ψ :=
        (powerSeriesIdentity_7 analyticAt_const hψ).trans (by rw [powerSeriesIdentity_19])
      rw [powerSeriesIdentity_5 hp.1 (by fun_prop), hp.2, hy]

theorem mvPolynomialEqZero_27 {j₀ : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    {A : MvPolynomial (Fin 2) ℂ}
    (h : MvPolynomial.aeval ![C j₀ + X, C j₀ + powerSeries_3 ψ] A = 0) :
    ∀ᶠ s in 𝓝 0, MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A = 0 := by
  obtain ⟨ha, ht⟩ := analyticAtEqMvPolynomial (j₀ := j₀) hψ A
  exact fIdentity_26 ha (ht.trans h)

end Corollaries
