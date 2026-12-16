import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff Convolution

namespace Arithmetic.Hyperbolic.ConvolutionExistsAtConvolutionTheory

variable {n : ℕ} {ρ : Space n → ℝ} {f : Space n → ℂ}

theorem univGtSub (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (y : Space n) :
    ContDiffHasCompactSupportCondition univ (fun x => ((ρ (y - x) : ℝ) : ℂ)) := by
  refine ⟨ofRealCLM.contDiff.comp (hρ.comp (contDiff_const.sub contDiff_id)), ?_, subset_univ _⟩
  have h1 : HasCompactSupport (fun x => ρ (y - x)) := hc.comp_homeomorph (Homeomorph.subLeft y)
  exact h1.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)

theorem lsmulEqIntegral (y : Space n) :
    (ρ ⋆[lsmul ℝ ℝ, volume] f) y = ∫ x, f x * ((ρ (y - x) : ℝ) : ℂ) := by
  rw [convolution_lsmul_swap]
  congr 1
  ext x
  rw [Complex.real_smul, mul_comm]

private theorem fderivIdentity_90 (hρ : ContDiff ℝ ∞ ρ) (y x w : Space n) :
    fderiv ℝ (fun x => ((ρ (y - x) : ℝ) : ℂ)) x w = -((fderiv ℝ ρ (y - x) w : ℝ) : ℂ) := by
  have hd : HasFDerivAt ρ (fderiv ℝ ρ (y - x)) (y - x) :=
    ((hρ.differentiable (by simp)) (y - x)).hasFDerivAt
  have hs : HasFDerivAt (fun x : Space n => y - x) (-ContinuousLinearMap.id ℝ (Space n)) x := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).const_sub y
  have h : HasFDerivAt (fun x => ((ρ (y - x) : ℝ) : ℂ)) _ x :=
    (ofRealCLM.hasFDerivAt (x := ρ (y - x))).comp x (hd.comp x hs)
  rw [h.fderiv]
  simp

private theorem integrableGtMul_3 (hf : LocallyIntegrable f volume) {g : Space n → ℂ}
    (hg : Continuous g) (hcg : HasCompactSupport g) : Integrable (fun x => f x * g x) := by
  simpa [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hg hcg

theorem integrableGtMul_2 (hf : LocallyIntegrable f volume) {θ : Space n → ℂ} (hθ : ContDiffHasCompactSupportCondition univ θ)
    (v : Space n) : Integrable (fun x => f x * endInProof_2 θ x v) := by
  have hd : Continuous (fderiv ℝ θ) := hθ.1.continuous_fderiv (by simp)
  refine integrableGtMul_3 hf ?_ ?_
  · unfold endInProof_2
    fun_prop
  · exact (hθ.2.1.fderiv ℝ).comp_left
      (g := fun T : Space n →L[ℝ] ℂ => (T v - I * T (I • v)) / 2) (by simp)

theorem integrableGtMul (hf : LocallyIntegrable f volume) {θ : Space n → ℂ} (hθ : ContDiffHasCompactSupportCondition univ θ)
    (v : Space n) : Integrable (fun x => f x * fderivInProof_2 θ x v) := by
  have hd : Continuous (fderiv ℝ θ) := hθ.1.continuous_fderiv (by simp)
  refine integrableGtMul_3 hf ?_ ?_
  · unfold fderivInProof_2
    fun_prop
  · exact (hθ.2.1.fderiv ℝ).comp_left
      (g := fun T : Space n →L[ℝ] ℂ => (T v + I * T (I • v)) / 2) (by simp)

theorem integrableGtGaussianReal (hf : LocallyIntegrable f volume) {θ : Space n → ℂ} (hθ : ContDiffHasCompactSupportCondition univ θ) :
    Integrable (fun x => f x * θ x) :=
  integrableGtMul_3 hf hθ.1.continuous hθ.2.1

theorem contDiffLsmul (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (ρ ⋆[lsmul ℝ ℝ, volume] f) :=
  hc.contDiff_convolution_left (lsmul ℝ ℝ) hρ hf

private theorem fderivIdentity_135 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y w : Space n) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] f) y w = ∫ x, f x * ((fderiv ℝ ρ (y - x) w : ℝ) : ℂ) := by
  have algebraMapInProof_148 : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  have hI : ConvolutionExistsAt (fderiv ℝ ρ) f y ((lsmul ℝ ℝ).precompL (Space n)) volume :=
    (hc.fderiv ℝ).convolutionExists_left _ (hρ.continuous_fderiv (by simp)) hf y
  rw [(hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) algebraMapInProof_148 hf y).fderiv, convolution_def,
    ContinuousLinearMap.integral_apply (show Integrable (fun t =>
      (lsmul ℝ ℝ).precompL (Space n) (fderiv ℝ ρ t) (f (y - t))) volume from hI)]
  simp only [precompL_apply, lsmul_apply]
  rw [← integral_sub_left_eq_self _ volume y]
  congr 1
  ext x
  rw [sub_sub_cancel, Complex.real_smul, mul_comm]

private theorem integrableGtFderiv_2 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y w : Space n) :
    Integrable (fun x => f x * ((fderiv ℝ ρ (y - x) w : ℝ) : ℂ)) := by
  have hd : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv (by simp)
  refine integrableGtMul_3 hf (by fun_prop) ?_
  have h1 : HasCompactSupport (fun x => fderiv ℝ ρ (y - x)) :=
    (hc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft y)
  exact h1.comp_left (g := fun T : Space n →L[ℝ] ℝ => ((T w : ℝ) : ℂ)) (by simp)

theorem lsmulEqIntegral_2 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y v : Space n) :
    endInProof_2 (ρ ⋆[lsmul ℝ ℝ, volume] f) y v = -∫ x, f x * endInProof_2 (fun x => ((ρ (y - x) : ℝ) : ℂ)) x v := by
  have ha := integrableGtFderiv_2 hρ hc hf y v
  have hb := (integrableGtFderiv_2 hρ hc hf y (I • v)).const_mul I
  unfold endInProof_2
  simp only [fderivIdentity_90 hρ, fderivIdentity_135 hρ hc hf]
  rw [← integral_const_mul, ← integral_sub ha hb, ← integral_div, ← integral_neg]
  congr 1
  ext x
  ring

theorem lsmulEqIntegral_3 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y v : Space n) :
    fderivInProof_2 (ρ ⋆[lsmul ℝ ℝ, volume] f) y v = -∫ x, f x * fderivInProof_2 (fun x => ((ρ (y - x) : ℝ) : ℂ)) x v := by
  have ha := integrableGtFderiv_2 hρ hc hf y v
  have hb := (integrableGtFderiv_2 hρ hc hf y (I • v)).const_mul I
  unfold fderivInProof_2
  simp only [fderivIdentity_90 hρ, fderivIdentity_135 hρ hc hf]
  rw [← integral_const_mul, ← integral_add ha hb, ← integral_div, ← integral_neg]
  congr 1
  ext x
  ring

theorem lsmulEqZero {r R : ℝ} (hρ : ∀ t : Space n, r ≤ ‖t‖ → ρ t = 0)
    (hf : ∀ x : Space n, R < ‖x‖ → f x = 0) (y : Space n) (hy : R + r < ‖y‖) :
    (ρ ⋆[lsmul ℝ ℝ, volume] f) y = 0 := by
  rw [convolution_lsmul]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : r ≤ ‖t‖
  · simp [hρ t ht]
  · have h1 : R < ‖y - t‖ := by
      have := norm_sub_norm_le y t
      linarith [not_le.mp ht]
    simp [hf _ h1]

end Arithmetic.Hyperbolic.ConvolutionExistsAtConvolutionTheory
