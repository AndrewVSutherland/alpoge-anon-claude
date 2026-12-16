import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.MilnorWood.Order.ImCLMApplySetIntegralCompSmulOfPosTheory

open Hyperbolic (ClosedBallContDiffAtCondition fderivInProof_2)

private def arithmeticOrder_13 (a : ℂ → ℂ →L[ℝ] ℝ) (t : ℂ) : ℂ := (a t 1 : ℂ) - I * (a t I)

private theorem mulIdentity_1462 (a : ℂ → ℂ →L[ℝ] ℝ) (t v : ℂ) : (arithmeticOrder_13 a t * v).re = a t v := by
  have hvImpl : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
  have : a t v = v.re * a t 1 + v.im * a t I := by
    rw [congrArg (a t) hvImpl, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [this, arithmeticOrder_13]
  simp [Complex.mul_re]
  ring

private theorem contDiffInProof_14 {a : ℂ → ℂ →L[ℝ] ℝ} (ha : ContDiff ℝ 1 a) : ContDiff ℝ 1 (arithmeticOrder_13 a) := by
  unfold arithmeticOrder_13
  have h1 : ContDiff ℝ 1 (fun t => (a t 1 : ℂ)) := ofRealCLM.contDiff.comp (ha.clm_apply contDiff_const)
  have h2 : ContDiff ℝ 1 (fun t => (a t I : ℂ)) := ofRealCLM.contDiff.comp (ha.clm_apply contDiff_const)
  exact h1.sub (contDiff_const.mul h2)

private theorem fderivIdentity_102 {a : ℂ → ℂ →L[ℝ] ℝ} (ha : ContDiff ℝ 1 a) (t : ℂ) :
    (fderivInProof_2 (arithmeticOrder_13 a) t 1).im = -fderivInProof_7 a t / 2 := by
  have hd : DifferentiableAt ℝ a t := (ha.differentiable one_ne_zero) t
  have happ : ∀ u : ℂ, HasFDerivAt (fun w => (a w u : ℂ))
      (ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ a t))) t := fun u =>
    ofRealCLM.hasFDerivAt.comp t ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp t hd.hasFDerivAt)
  have h := (happ 1).sub ((happ I).const_mul I)
  have hg : fderiv ℝ (arithmeticOrder_13 a) t = _ := h.fderiv
  simp only [fderivInProof_2, hg, fderivInProof_7]
  simp [Complex.div_ofNat_im]
  ring

private theorem fderivIdentity_86 {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (c : ℂ) (ρ : ℝ) (z : ℂ) :
    fderivInProof_2 (fun w => g (c + ρ • w)) z 1 = ρ * fderivInProof_2 g (c + ρ • z) 1 := by
  have hd : DifferentiableAt ℝ g (c + ρ • z) := (hg.differentiable one_ne_zero) _
  have hl : HasFDerivAt (fun w : ℂ => c + ρ • w) (ρ • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id z).const_smul ρ).const_add c
  have h : fderiv ℝ (fun w => g (c + ρ • w)) z = (fderiv ℝ g (c + ρ • z)).comp (ρ • ContinuousLinearMap.id ℝ ℂ) :=
    (hd.hasFDerivAt.comp z hl).fderiv
  simp only [fderivInProof_2, h]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
  rw [map_smul, map_smul]
  simp only [Complex.real_smul]
  ring

theorem ballEqCircleMap (hG : ClosedBallContDiffAtCondition) {a : ℂ → ℂ →L[ℝ] ℝ} (ha : ContDiff ℝ 1 a) (c : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in ball c ρ, fderivInProof_7 a t = ∫ θ in (0 : ℝ)..2 * Real.pi, a (circleMap c ρ θ) (deriv (circleMap c ρ) θ) := by
  set g := arithmeticOrder_13 a with hgdef
  have hg : ContDiff ℝ 1 g := contDiffInProof_14 ha
  set F : ℂ → ℂ := fun t => fderivInProof_2 g t 1 with hF
  have hFc : Continuous F := by
    have h := hg.continuous_fderiv one_ne_zero
    simp only [hF, fderivInProof_2]
    fun_prop
  have hG2Impl := hG.2 (fun w => g (c + ρ • w)) fun z _ =>
    (hg.comp (contDiff_const.add (contDiff_id.const_smul ρ))).contDiffAt
  simp only [fderivIdentity_86 hg c ρ] at hG2Impl
  have hUopenInProof : ∫ z in ball (0 : ℂ) 1, (ρ : ℂ) * F (c + ρ • z) = (ρ : ℂ)⁻¹ * ∫ t in ball c ρ, F t := by
    rw [integral_const_mul]
    have hs := Measure.setIntegral_comp_smul_of_pos volume (fun x => F (c + x)) (ball (0 : ℂ) 1) hρ
    rw [hs, smul_unitBall_of_pos hρ, Complex.finrank_real_complex]
    have htrImpl : ∫ x in ball (0 : ℂ) ρ, F (c + x) = ∫ t in ball c ρ, F t := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      rw [← integral_add_left_eq_self c (μ := volume) (f := (ball c ρ).indicator F)]
      congr 1
      ext x
      simp only [indicator, mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_left]
    rw [htrImpl, Complex.real_smul]
    push_cast
    field_simp
  have key : (ρ : ℂ)⁻¹ * ∫ t in ball c ρ, F t =
      Real.pi * Real.circleAverage (fun z => g (c + ρ • z) * z) 0 1 := by
    rw [← hUopenInProof]; exact hG2Impl
  set H : ℝ → ℂ := fun θ => g (c + ρ • circleMap 0 1 θ) * circleMap 0 1 θ with hH
  have hHc : Continuous H := by
    have := hg.continuous
    simp only [hH]
    fun_prop
  rw [Real.circleAverage_def] at key
  have hIntegrableEqBy : IntegrableOn F (ball c ρ) :=
    (hFc.continuousOn.integrableOn_compact (isCompact_closedBall c ρ)).mono_set ball_subset_closedBall
  have hL : ∫ t in ball c ρ, fderivInProof_7 a t = -2 * (∫ t in ball c ρ, F t).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hIntegrableEqBy, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun t _ => ?_
    simp only [hF, Complex.imCLM_apply]
    rw [fderivIdentity_102 ha t]
    ring
  have hR : ∫ θ in (0 : ℝ)..2 * Real.pi, a (circleMap c ρ θ) (deriv (circleMap c ρ) θ) =
      -ρ * (∫ θ in (0 : ℝ)..2 * Real.pi, H θ).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm (hHc.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Complex.imCLM_apply, hH]
    rw [deriv_circleMap, ← mulIdentity_1462]
    have h1 : circleMap c ρ θ = c + ρ • circleMap 0 1 θ := by
      simp [circleMap, Complex.real_smul]
    have h2 : circleMap 0 ρ θ = (ρ : ℂ) * circleMap 0 1 θ := by simp [circleMap]
    rw [h1, h2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hA : ∫ t in ball c ρ, F t = ρ * (Real.pi * ((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, H θ)) := by
    rw [← key, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hρ.ne'), one_mul]
  rw [hL, hR, hA]
  simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  field_simp

end Arithmetic.MilnorWood.Order.ImCLMApplySetIntegralCompSmulOfPosTheory
