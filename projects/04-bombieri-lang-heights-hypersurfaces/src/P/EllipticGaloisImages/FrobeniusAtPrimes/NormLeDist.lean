module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.IsFrobeniusAt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Manifold



theorem normLeDist {f : ℍ → ℂ} (hf : MDiff f) (z₀ : ℍ) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ z : ℍ, dist z z₀ < δ → ‖f z - f z₀‖ ≤ C * dist z z₀ := by
  have hU : DifferentiableOn ℂ (f ∘ ofComplex) {w : ℂ | 0 < w.im} := mdifferentiable_iff.mp hf
  have hcomapImpl : ContDiffAt ℂ 1 (f ∘ ofComplex) (z₀ : ℂ) :=
    (hU.contDiffOn isOpen_upperHalfPlaneSet).contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds z₀.im_pos)
  obtain ⟨K, t, ht, hK⟩ := hcomapImpl.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
  have himImpl : 0 < z₀.im := z₀.im_pos
  refine ⟨K * (2 * z₀.im), min 1 (ε / (2 * z₀.im)), lt_min one_pos (by positivity), ?_⟩
  intro z hz
  have hd0Impl : 0 ≤ dist z z₀ := dist_nonneg
  have hd1Impl : dist z z₀ < 1 := hz.trans_le (min_le_left _ _)
  have hDistEqTransLe_2 : dist z z₀ < ε / (2 * z₀.im) := hz.trans_le (min_le_right _ _)
  have hexpImpl : Real.exp (dist z z₀) - 1 ≤ 2 * dist z z₀ := by
    have h := Real.abs_exp_sub_one_le (x := dist z z₀) (by rw [abs_of_nonneg hd0Impl]; exact hd1Impl.le)
    rw [abs_of_nonneg hd0Impl] at h
    exact (le_abs_self _).trans h
  have hDistEqBy_44 : dist (z : ℂ) z₀ ≤ 2 * z₀.im * dist z z₀ := by
    calc dist (z : ℂ) z₀ ≤ z₀.im * (Real.exp (dist z z₀) - 1) := dist_coe_le z z₀
      _ ≤ z₀.im * (2 * dist z z₀) := mul_le_mul_of_nonneg_left hexpImpl himImpl.le
      _ = 2 * z₀.im * dist z z₀ := by ring
  have hzt : (z : ℂ) ∈ t := by
    apply hball
    rw [Metric.mem_ball]
    calc dist (z : ℂ) z₀ ≤ 2 * z₀.im * dist z z₀ := hDistEqBy_44
      _ < 2 * z₀.im * (ε / (2 * z₀.im)) := mul_lt_mul_of_pos_left hDistEqTransLe_2 (by positivity)
      _ = ε := by field_simp
  have hHballIdentity : (z₀ : ℂ) ∈ t := hball (Metric.mem_ball_self hε)
  have hL := hK.dist_le_mul (z : ℂ) hzt (z₀ : ℂ) hHballIdentity
  simp only [Function.comp_apply, ofComplex_apply] at hL
  rw [← dist_eq_norm]
  calc dist (f z) (f z₀) ≤ K * dist (z : ℂ) z₀ := hL
    _ ≤ K * (2 * z₀.im * dist z z₀) := mul_le_mul_of_nonneg_left hDistEqBy_44 K.coe_nonneg
    _ = K * (2 * z₀.im) * dist z z₀ := by ring

end Corollaries
