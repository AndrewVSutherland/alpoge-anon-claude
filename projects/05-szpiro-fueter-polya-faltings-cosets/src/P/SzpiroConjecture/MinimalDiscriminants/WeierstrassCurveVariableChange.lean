module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic

public section

namespace Corollaries

open MeasureTheory

private lemma twoCubicIdentity (W : WeierstrassCurve ℂ)
    (C : WeierstrassCurve.VariableChange ℂ) (x : ℂ) :
    twoCubic (C • W) x = (↑C.u⁻¹ : ℂ) ^ 6 * twoCubic W ((C.u : ℂ) ^ 2 * x + C.r) := by
  have hu : (C.u : ℂ) ≠ 0 := C.u.ne_zero
  simp only [twoCubic, WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
    WeierstrassCurve.variableChange_b₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma integralIdentity_54 (f : ℂ → ℝ) {c : ℂ} (hc : c ≠ 0) (r : ℂ) :
    ∫ x, f (c * x + r) = (‖c‖ ^ 2)⁻¹ * ∫ y, f y := by
  have hdetImpl : LinearMap.det (LinearMap.mulLeft ℝ c : ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2 := by
    rw [show (LinearMap.mulLeft ℝ c : ℂ →ₗ[ℝ] ℂ) = (LinearMap.mulLeft ℂ c).restrictScalars ℝ
      from rfl, LinearMap.det_restrictScalars, LinearMap.det_mulLeft,
      Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hpos : 0 < ‖c‖ ^ 2 := by positivity
  have hmapImpl : Measure.map (fun x : ℂ => c * x) volume =
      ENNReal.ofReal (‖c‖ ^ 2)⁻¹ • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
      (f := LinearMap.mulLeft ℝ c) (by rw [hdetImpl]; exact hpos.ne')
    rw [hdetImpl, abs_of_pos (inv_pos.2 hpos)] at h
    exact h
  calc ∫ x, f (c * x + r) = ∫ x, (fun y => f (y + r)) (c * x) := rfl
    _ = ∫ y, f (y + r) ∂(Measure.map (fun x : ℂ => c * x) volume) :=
      (MeasurableEmbedding.integral_map (f := fun x : ℂ => c * x)
        (Homeomorph.mulLeft₀ c hc).measurableEmbedding (fun y => f (y + r))).symm
    _ = (‖c‖ ^ 2)⁻¹ * ∫ y, f y := by
      rw [hmapImpl, integral_smul_measure, integral_add_right_eq_self,
        ENNReal.toReal_ofReal (inv_pos.2 hpos).le, smul_eq_mul]

private lemma curveAreaIdentity (W : WeierstrassCurve ℂ)
    (C : WeierstrassCurve.VariableChange ℂ) :
    curveArea (C • W) = ‖(C.u : ℂ)‖ ^ 2 * curveArea W := by
  have hu : (C.u : ℂ) ≠ 0 := C.u.ne_zero
  have hfunImpl : (fun x => ‖twoCubic (C • W) x‖⁻¹) =
      fun x => ‖(C.u : ℂ)‖ ^ 6 * (fun y => ‖twoCubic W y‖⁻¹) ((C.u : ℂ) ^ 2 * x + C.r) := by
    funext x
    rw [twoCubicIdentity, norm_mul, norm_pow, Units.val_inv_eq_inv_val, norm_inv,
      mul_inv, inv_pow, inv_inv]
  unfold curveArea
  rw [hfunImpl, integral_const_mul,
    integralIdentity_54 (fun y => ‖twoCubic W y‖⁻¹) (pow_ne_zero 2 hu) C.r,
    norm_pow]
  field_simp

theorem weierstrassCurveVariableChange : WeierstrassCurveVariableChange_5 := by
  intro W C
  rw [curveAreaIdentity, WeierstrassCurve.variableChange_Δ, norm_mul, norm_pow,
    Units.val_inv_eq_inv_val, norm_inv]
  field_simp

end Corollaries
