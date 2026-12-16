module

public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.IciMeasurableSetIci

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology

theorem tendstoAtTop_14 {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}
    (hG : LipschitzOnWith L G (Set.Ici 0))
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (fderivInProof_20 : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t)) :
    Tendsto G atTop (𝓝 0) := by
  have key : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T in atTop, |G T| ≤ L * c * iciInProof + ε := by
    intro c hc ε hε
    have hCoeffMemSubring : LipschitzOnWith (L * c.toNNReal) (fun t => G (c * t)) (Set.Ici 0) := by
      refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
      have h := hG.dist_le_mul (c * x) (mul_nonneg hc.le hx) (c * y) (mul_nonneg hc.le hy)
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hc.le]
      calc dist (G (c * x)) (G (c * y)) ≤ L * dist (c * x) (c * y) := h
        _ = L * c * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc]
          ring
    have hFc : ContinuousOn (fun s : ℂ => (c : ℂ)⁻¹ * F (s / c)) {s : ℂ | 0 ≤ s.re} := by
      refine continuousOn_const.mul (hF.comp (by fun_prop) (fun s hs => ?_))
      simp only [Set.mem_ofPred_eq, Complex.div_ofReal_re] at hs ⊢
      exact div_nonneg hs hc.le
    have hMulIdentity_310 : ∀ s : ℂ, 0 < s.re → (c : ℂ)⁻¹ * F (s / c) =
        ∫ t in Set.Ioi (0 : ℝ), (G (c * t) : ℂ) * Complex.exp (-s * t) := by
      intro s hs
      have hs' : 0 < (s / c).re := by
        rw [Complex.div_ofReal_re]
        exact div_pos hs hc
      rw [fderivInProof_20 _ hs']
      have h := integral_comp_mul_left_Ioi
        (fun v : ℝ => (G v : ℂ) * Complex.exp (-(s / c) * v)) 0 hc
      rw [mul_zero] at h
      have h2 : (fun x : ℝ => (G (c * x) : ℂ) * Complex.exp (-s * x)) =
          fun x => (fun v : ℝ => (G v : ℂ) * Complex.exp (-(s / c) * v)) (c * x) := by
        funext x
        have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
        simp only [Complex.ofReal_mul]
        congr 2
        field_simp
      rw [h2, h, Complex.real_smul, Complex.ofReal_inv]
    have h := addBound_296 hCoeffMemSubring hFc hMulIdentity_310 hε
    filter_upwards [(tendsto_id.atTop_div_const hc).eventually h] with T hT
    have hcTImpl : c * (T / c) = T := by field_simp
    simp only [id, hcTImpl, NNReal.coe_mul, Real.coe_toNNReal _ hc.le] at hT
    exact hT
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  have hM : 0 ≤ (L : ℝ) * iciInProof := mul_nonneg L.coe_nonneg valueNonneg_189
  have hc : 0 < ε / (4 * (L * iciInProof + 1)) := div_pos hε (by positivity)
  filter_upwards [key _ hc (ε / 4) (by linarith)] with T hT
  rw [Real.dist_eq, sub_zero]
  have hle : (L : ℝ) * (ε / (4 * (L * iciInProof + 1))) * iciInProof ≤ ε / 4 := by
    have hpos : 0 < (L : ℝ) * iciInProof + 1 := by linarith
    rw [show (L : ℝ) * (ε / (4 * (L * iciInProof + 1))) * iciInProof =
      ε / 4 * ((L * iciInProof) / (L * iciInProof + 1)) by field_simp]
    exact mul_le_of_le_one_right (by linarith) ((div_le_one hpos).2 (by linarith))
  linarith

end ZeroFreeHalfPlane
