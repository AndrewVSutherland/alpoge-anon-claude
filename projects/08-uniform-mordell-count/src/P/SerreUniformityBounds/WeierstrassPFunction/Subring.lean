module
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition

@[expose] public section

namespace Corollaries

namespace IteratedDerivFunIdZeroIteratedTheory

open PowerSeries Filter Topology

theorem powerSeriesEqFactorial (f : ℂ → ℂ) (n : ℕ) :
    coeff n (powerSeries_3 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [powerSeries_3, coeff_mk]

theorem constantCoeffIdentity_6 (f : ℂ → ℂ) :
    constantCoeff (powerSeries_3 f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, powerSeriesEqFactorial]
  simp

theorem powerSeriesIdentity_38 {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    powerSeries_3 f = powerSeries_3 g := by
  ext n
  rw [powerSeriesEqFactorial, powerSeriesEqFactorial, h.iteratedDeriv_eq n]

theorem powerSeriesIdentity_7 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    powerSeries_3 (fun s ↦ f s + g s) = powerSeries_3 f + powerSeries_3 g := by
  ext n
  rw [map_add, powerSeriesEqFactorial, powerSeriesEqFactorial, powerSeriesEqFactorial,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem powerSeriesIdentity_24 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    powerSeries_3 (fun s ↦ f s - g s) = powerSeries_3 f - powerSeries_3 g := by
  ext n
  rw [map_sub, powerSeriesEqFactorial, powerSeriesEqFactorial, powerSeriesEqFactorial,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem powerSeriesIdentity_5 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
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

theorem powerSeriesIdentity_19 (c : ℂ) : powerSeries_3 (fun _ ↦ c) = C c := by
  ext n
  rw [powerSeriesEqFactorial, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

theorem powerSeriesEqX : powerSeries_3 (fun s ↦ s) = X := by
  ext n
  rw [powerSeriesEqFactorial, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

theorem fIdentity_26 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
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

def subringInProof_317 : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' ha hb := AnalyticAt.mul ha hb
  one_mem' := analyticAt_const
  add_mem' ha hb := AnalyticAt.add ha hb
  zero_mem' := analyticAt_const
  neg_mem' ha := AnalyticAt.neg ha

theorem analyticAtInProof_35 (f : subringInProof_317) : AnalyticAt ℂ (f : ℂ → ℂ) 0 := f.2

noncomputable def subringLaurentSeries_2 : subringInProof_317 →+* LaurentSeries ℂ where
  toFun f := HahnSeries.ofPowerSeries ℤ ℂ (powerSeries_3 f)
  map_one' := by
    change HahnSeries.ofPowerSeries ℤ ℂ (powerSeries_3 fun _ ↦ (1 : ℂ)) = 1
    rw [powerSeriesIdentity_19, map_one, map_one]
  map_mul' f g := by
    change HahnSeries.ofPowerSeries ℤ ℂ (powerSeries_3 fun s ↦ f.1 s * g.1 s) = _
    rw [powerSeriesIdentity_5 f.2 g.2, map_mul]
  map_zero' := by
    change HahnSeries.ofPowerSeries ℤ ℂ (powerSeries_3 fun _ ↦ (0 : ℂ)) = 0
    rw [powerSeriesIdentity_19, map_zero, map_zero]
  map_add' f g := by
    change HahnSeries.ofPowerSeries ℤ ℂ (powerSeries_3 fun s ↦ f.1 s + g.1 s) = _
    rw [powerSeriesIdentity_7 f.2 g.2, map_add]

def subringInProof_260 (t : ℂ) : subringInProof_317 →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) t).comp subringInProof_317.subtype

theorem subringInProof_449 (t : ℂ) (f : subringInProof_317) : subringInProof_260 t f = (f : ℂ → ℂ) t := rfl

theorem hahnSeriesOfPowerSeriesEq {f g : subringInProof_317}
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), subringInProof_260 t f = subringInProof_260 t g) :
    subringLaurentSeries_2 f = subringLaurentSeries_2 g :=
  congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (powerSeriesIdentity_38 h)

theorem subringEqZero_2 {f : subringInProof_317} (h : subringLaurentSeries_2 f = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), subringInProof_260 t f = 0 := by
  have h' : powerSeries_3 (f : ℂ → ℂ) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h
  exact fIdentity_26 f.2 h'

theorem valueNeZero_469 {f : subringInProof_317} (h : subringInProof_260 0 f ≠ 0) : subringLaurentSeries_2 f ≠ 0 := by
  intro h0
  have h' : powerSeries_3 (f : ℂ → ℂ) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h0
  apply h
  rw [subringInProof_449, ← constantCoeffIdentity_6 (f : ℂ → ℂ), h', map_zero]

noncomputable def subringInProof_286 (f : subringInProof_317) (h : subringInProof_260 0 f ≠ 0) : subringInProof_317 :=
  ⟨fun t ↦ ((f : ℂ → ℂ) t)⁻¹, AnalyticAt.inv f.2 h⟩

theorem subringIdentity_21 (f : subringInProof_317) (h : subringInProof_260 0 f ≠ 0) (t : ℂ) :
    subringInProof_260 t (subringInProof_286 f h) = (subringInProof_260 t f)⁻¹ := rfl

theorem subringIdentity_27 (f : subringInProof_317) (h : subringInProof_260 0 f ≠ 0) :
    subringLaurentSeries_2 (subringInProof_286 f h) = (subringLaurentSeries_2 f)⁻¹ := by
  have hc : ∀ᶠ t in 𝓝 (0 : ℂ), subringInProof_260 t f ≠ 0 :=
    (analyticAtInProof_35 f).continuousAt.eventually_ne h
  have h1 : subringLaurentSeries_2 (subringInProof_286 f h * f) = subringLaurentSeries_2 1 := hahnSeriesOfPowerSeriesEq (by
    filter_upwards [hc] with t ht
    rw [map_mul, subringIdentity_21, map_one, inv_mul_cancel₀ ht])
  rw [map_mul, map_one] at h1
  exact eq_inv_of_mul_eq_one_left h1

def subringInProof_221 : subringInProof_317 := ⟨fun t ↦ t, analyticAt_id⟩

theorem subringEqHahnSeries : subringLaurentSeries_2 subringInProof_221 = HahnSeries.single 1 1 := by
  change HahnSeries.ofPowerSeries ℤ ℂ (powerSeries_3 fun t ↦ t) = _
  rw [powerSeriesEqX, HahnSeries.ofPowerSeries_X]

end IteratedDerivFunIdZeroIteratedTheory

end Corollaries
