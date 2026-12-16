module

public import P.Framework.SubmoduleSystems.L2Filtrations.StrictMonoGtStep
public import P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration.IntegralMapAemeasurableTheory
variable {L : Type*} [CompleteRankLattice L]

theorem integrableGtGaussianReal (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointRankMeasure x y) :=
  (memLpGtMeasure x y).integrable_mul (memLpGtMeasure_2 x y)

theorem integralIdentity_41 (x : L2Filtration L) : mixedMoment x x = ∫ a, a ^ 2 ∂x.rankMeasure := by
  rw [mixedMoment, measureIdentity_12, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem measureIdentity_33 (x y : L2Filtration L) : mixedMoment x x = ∫ p, p.1 ^ 2 ∂jointRankMeasure x y := by
  rw [integralIdentity_41, ← map_fst_jointRankMeasure x y, integral_map (by fun_prop) (by fun_prop)]

theorem measureIdentity_35 (x y : L2Filtration L) : mixedMoment y y = ∫ p, p.2 ^ 2 ∂jointRankMeasure x y := by
  rw [integralIdentity_41, ← map_snd_jointRankMeasure x y, integral_map (by fun_prop) (by fun_prop)]

theorem measureEqAdd_2 (x y : L2Filtration L) (α β γ : ℝ) :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂jointRankMeasure x y =
      α * mixedMoment x x + β * mixedMoment y y + γ * mixedMoment x y := by
  have h1 := ((memLpGtMeasure x y).integrable_sq).const_mul α
  have h2 := ((memLpGtMeasure_2 x y).integrable_sq).const_mul β
  rw [integral_add (h1.fun_add h2) ((integrableGtGaussianReal x y).const_mul γ), integral_add h1 h2]
  simp only [integral_const_mul, ← measureIdentity_33 x y, ← measureIdentity_35 x y]
  rfl

private theorem measureEqIoc {x y : L2Filtration L} {f : ℝ × ℝ → ℝ} (α β γ : ℝ)
    (h : ∀ p : ℝ × ℝ, f p = α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) :
    ∫ p, f p ∂jointRankMeasure x y = α * mixedMoment x x + β * mixedMoment y y + γ * mixedMoment x y := by
  simp_rw [h, measureEqAdd_2]

theorem distEqAdd_4 (x y : L2Filtration L) : dist x y ^ 2 = mixedMoment x x + mixedMoment y y - 2 * mixedMoment x y := by
  rw [dist_sq_eq_integral_sq_sub, measureEqIoc 1 1 (-2) fun _ => by ring]
  ring

theorem evalIffEqMul_8 (s t : ℝ≥0) (x y : L2Filtration L) : mixedMoment (dilate s x) (dilate t y) = s * t * mixedMoment x y := by
  rw [mixedMoment, measureIdentity_13, integral_map (by fun_prop) (by fun_prop),
    measureEqIoc 0 0 (s * t) fun _ => by ring]
  ring

theorem evalIffEqX (x : L2Filtration L) : dilate 1 x = x :=
  xEqY_3 dense_univ fun a _ => by simp [evalIffEqStep one_ne_zero]

theorem evalIffEqConst (x : L2Filtration L) : dilate 0 x = const 0 :=
  xEqY_3 dense_univ fun a _ => by simp [zModEqCone]

theorem evalIffEqMul_6 (t : ℝ≥0) (x y : L2Filtration L) : mixedMoment x (dilate t y) = t * mixedMoment x y := by
  simpa [evalIffEqX] using evalIffEqMul_8 1 t x y

theorem constEqZero_9 (x : L2Filtration L) : mixedMoment x (const 0) = 0 := by
  simpa [evalIffEqConst] using evalIffEqMul_6 0 x x

theorem distIdentity_76 (x : L2Filtration L) : dist x (const 0) ^ 2 = mixedMoment x x := by
  simp [distEqAdd_4, constEqZero_9]

theorem addIdentity_579 (x y : L2Filtration L) :
    mixedMoment (convolution x y) (convolution x y) = mixedMoment x x + mixedMoment y y + 2 * mixedMoment x y := by
  rw [integralIdentity_41, addIdentity_60, integral_map (by fun_prop) (by fun_prop),
    measureEqIoc 1 1 2 fun _ => by ring]
  ring

theorem addIdentity_498 (x y : L2Filtration L) : mixedMoment x (convolution x y) = mixedMoment x x + mixedMoment x y := by
  rw [mixedMoment, evalIffEqMeasure, integral_map (by fun_prop) (by fun_prop),
    measureEqIoc 1 0 1 fun _ => by ring]
  ring

theorem iccHaveI : IsCompleteCAT0 (L2Filtration L) := by
  have : CompleteSpace (L2Filtration L) := completeSpace
  refine IsCompleteCAT0.priorityNormedAddCommGroup dense_finiteRange fun x hx y hy =>
    ⟨dilate (1 / 2) (convolution x y), fun z _ => ?_⟩
  have := measureIntegrableBound z hx hy
  simp only [distEqAdd_4]
  rw [evalIffEqMul_8, evalIffEqMul_6, addIdentity_579]
  push_cast
  linarith

theorem evalIffIdentity_2 (s t : ℝ≥0) (x : L2Filtration L) : dilate (s * t) x = dilate s (dilate t x) := by
  refine xEqY_3 dense_univ fun a _ => ?_
  rcases eq_or_ne s 0 with rfl | hs
  · simp [zModEqCone]
  have := not_le.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs))
  by_cases ht : t = 0 <;> simp [zModEqCone, hs, ht, this, constEqBot, div_div, div_nonpos_iff]

theorem distIdentity_72 (t : ℝ≥0) (x y : L2Filtration L) : dist (dilate t x) (dilate t y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    distEqAdd_4, distEqAdd_4, evalIffEqMul_8, evalIffEqMul_8, evalIffEqMul_8]
  ring

theorem distIdentity_77 (s t : ℝ≥0) (x : L2Filtration L) :
    dist (dilate s x) (dilate t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    sq_abs, distIdentity_76, distEqAdd_4, evalIffEqMul_8, evalIffEqMul_8, evalIffEqMul_8]
  ring

theorem distIdentity_70 (x y : L2Filtration L) : dist x (dilate (1 / 2) (convolution x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    distEqAdd_4, distEqAdd_4, evalIffEqMul_8, evalIffEqMul_6, addIdentity_579, addIdentity_498]
  push_cast
  ring

end L2Filtration.IntegralMapAemeasurableTheory
end ArithmeticProofFramework
