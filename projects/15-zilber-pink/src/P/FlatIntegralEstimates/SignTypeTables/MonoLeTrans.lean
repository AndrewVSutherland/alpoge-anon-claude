module
public import P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIndepFun

@[expose] public section

open Filter Topology

namespace ArithmeticProofFramework.Ultralimits.SqueezeZeroNormDivAtTopTheory
open UltrafilterFilterAtTopUniformOnData
variable {R : UltrafilterFilterAtTopUniformOnData}

theorem tendstoGtFilter_7 {f : ℕ → ℝ} {t : ℝ} (h : ∀ i, f i = t * R.J i) :
    Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendstoFilter.eventually_gt_atTop 0] with i hJImpl
  rw [h, mul_div_cancel_right₀ _ hJImpl.ne']

theorem tendstoGtFilter_8 {f g : ℕ → ℝ} {t C : ℝ} (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (h : ∀ᶠ i in (R.U : Filter ℕ), |f i - g i| ≤ C) : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  have h0 : Tendsto (fun i => (f i - g i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendstoFilter)
    filter_upwards [h, tendstoFilter.eventually_gt_atTop 0] with i hi hJImpl
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hJImpl]
    exact div_le_div_of_nonneg_right hi hJImpl.le
  have hs := hg.add h0
  rw [add_zero] at hs
  exact hs.congr fun i => by ring

theorem filterInProof_17 {u : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 t)) : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds ht)] with i hi
  by_contra hlt
  rcases (show u i = 0 ∨ u i = 1 by omega) with h0 | h0 <;> simp [h0] at hi

theorem monoLeTrans {u v : ℕ → ℕ} (hvImpl : R.FilterExpCondition_2 (coeffEqSupport v)) (h : ∀ i, u i ≤ v i) : R.FilterExpCondition_2 (coeffEqSupport u) := by
  obtain ⟨C, hC⟩ := hvImpl
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa [coeffEqSupport] using (Nat.cast_le (α := ℝ)).2 (h i)

end ArithmeticProofFramework.Ultralimits.SqueezeZeroNormDivAtTopTheory
