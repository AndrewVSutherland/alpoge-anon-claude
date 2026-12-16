module

public import P.BinaryFormInterpolation.NodePolynomials.Delta
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.StepLeDist2
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.FilterLeDist3
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.FilterLeDist4
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.IccImageNonneg
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegrableOnLim

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

def stepInProof_8 (c : SaturatedFiltration M) (κ : ℝ) (intermediateFieldFrame : ℕ) (θ : ℝ) : ℕ → SaturatedFamily M :=
  fun i => c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))

def distInProof_10 (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (κ : ℝ) (b : ℕ) (z a' : M.F) : ℝ :=
  dist z a' + √(radius a' ^ 2 + c.limUnderCofinite c / κ ^ 2 - 2 * c.isIntegralToSubring g a' / κ) + b

theorem stepLeDist_3 (hM : M.mass = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b intermediateFieldFrame : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * intermediateFieldFrame) {θ : ℝ} (hθ : 0 ≤ θ) (hBStrictBound : θ < b)
    (htop : ∀ x ≤ -κ * ((intermediateFieldFrame : ℝ) - b), c.step x = SaturatedFamily.const ⊤)
    (hbot : ∀ x > κ * ((intermediateFieldFrame : ℝ) - b), c.step x = SaturatedFamily.const ⊥) {z : M.F} (hz : IsIntegerStepWithin z intermediateFieldFrame) (a' : M.F) :
    subInProof_95 g intermediateFieldFrame b (stepInProof_8 c κ intermediateFieldFrame θ) z ≤ distInProof_10 c g κ b z a' ∧
      radius (z.shift intermediateFieldFrame) ^ 2 - iccImage_2 intermediateFieldFrame b (stepInProof_8 c κ intermediateFieldFrame θ) ≤
        2 * (2 * intermediateFieldFrame : ℕ) * distInProof_10 c g κ b z a' := by
  set D := distInProof_10 c g κ b z a' with denInProof_12
  set δ := subInProof_95 g intermediateFieldFrame b (stepInProof_8 c κ intermediateFieldFrame θ) z with hδ
  set N := iccImage_2 intermediateFieldFrame b (stepInProof_8 c κ intermediateFieldFrame θ) with hN
  set submoduleInProof_30 : ℝ := ((2 * intermediateFieldFrame : ℕ) : ℝ) with sqrtCard_3
  obtain ⟨hMulLeftCancelIdentity, hSubMemPow, hD⟩ := mvPolynomialInProof_54.filterLeDist hM c hg hκ hb finiteIndexInProof_16 hθ hBStrictBound htop hbot hz a'
  obtain ⟨hLeMulOfOneLeRightIdentity, hε2, hLogBound_45⟩ := mvPolynomialInProof_54.filterLeDist_2 hM c hg hκ hb finiteIndexInProof_16 hθ hBStrictBound htop hbot
  have hD0 : 0 ≤ D := by
    rw [denInProof_12]; unfold distInProof_10; positivity
  have hAdjoinMembership_3 : ∀ q : ℕ, 1 ≤ q →
      dist (subInProof_25 (z.shift intermediateFieldFrame) q) (mvPolynomialInProof_54.aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q) ≤ √(q : ℝ) * (D + hMulLeftCancelIdentity q) := by
    intro q hq
    have := hD q hq
    rw [denInProof_12]; unfold distInProof_10
    exact this
  constructor
  ·
    have hlim : Filter.Tendsto (fun q : ℕ => D + hMulLeftCancelIdentity q + submoduleInProof_30 * δ / q) Filter.atTop (nhds (D + 0 + 0)) :=
      (tendsto_const_nhds.add hSubMemPow).add (tendsto_const_div_atTop_nhds_zero_nat (submoduleInProof_30 * δ))
    rw [add_zero, add_zero] at hlim
    refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨2 * intermediateFieldFrame + 1, fun q hq => ?_⟩)
    have hq1Impl : 1 ≤ q := by omega
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq1Impl
    have hS : ((q : ℝ) - submoduleInProof_30) * δ ≤ √(q : ℝ) * dist (subInProof_25 (z.shift intermediateFieldFrame) q) (mvPolynomialInProof_54.aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q) :=
      mvPolynomialInProof_54.stepLeDist hM c hg hκ hb finiteIndexInProof_16 hθ hBStrictBound htop hbot hz (by omega)
    have hsq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq'.le
    have h1 : ((q : ℝ) - submoduleInProof_30) * δ ≤ q * (D + hMulLeftCancelIdentity q) := by
      calc ((q : ℝ) - submoduleInProof_30) * δ ≤ √(q : ℝ) * (√(q : ℝ) * (D + hMulLeftCancelIdentity q)) :=
            hS.trans (mul_le_mul_of_nonneg_left (hAdjoinMembership_3 q hq1Impl) (Real.sqrt_nonneg _))
        _ = q * (D + hMulLeftCancelIdentity q) := by rw [← mul_assoc, hsq]
    rw [show D + hMulLeftCancelIdentity q + submoduleInProof_30 * δ / q = ((D + hMulLeftCancelIdentity q) * q + submoduleInProof_30 * δ) / q by field_simp, le_div_iff₀ hq']
    nlinarith
  ·
    have hn0Impl : 0 ≤ radius (z.shift intermediateFieldFrame) := dist_nonneg
    have hnR : radius (z.shift intermediateFieldFrame) ≤ submoduleInProof_30 := mvPolynomialInProof_54.natAbsLeMul hM hz
    have inlInr : 0 ≤ N := mvPolynomialInProof_54.iccImageNonneg _
    have hlim : Filter.Tendsto (fun q : ℕ => D + √N + (hMulLeftCancelIdentity q + hLeMulOfOneLeRightIdentity q)) Filter.atTop (nhds (D + √N + (0 + 0))) :=
      tendsto_const_nhds.add (hSubMemPow.add hε2)
    rw [add_zero, add_zero] at hlim
    have hn : radius (z.shift intermediateFieldFrame) ≤ D + √N := by
      refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun q hq => ?_⟩)
      have hq' : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
      have hElimIdentity_15 : dist (subInProof_25 (z.shift intermediateFieldFrame) q) (subInProof_25 (0 : M.F) q) = √(q : ℝ) * radius (z.shift intermediateFieldFrame) :=
        distIdentity_40 _ _ q
      have htriImpl := dist_triangle (subInProof_25 (z.shift intermediateFieldFrame) q) (mvPolynomialInProof_54.aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q) (subInProof_25 (0 : M.F) q)
      have h2 : √(q : ℝ) * radius (z.shift intermediateFieldFrame) ≤ √(q : ℝ) * (D + √N + (hMulLeftCancelIdentity q + hLeMulOfOneLeRightIdentity q)) := by
        have := hLogBound_45 q hq
        rw [← hElimIdentity_15]
        calc _ ≤ _ := htriImpl
          _ ≤ √(q : ℝ) * (D + hMulLeftCancelIdentity q) + √(q : ℝ) * (√N + hLeMulOfOneLeRightIdentity q) := add_le_add (hAdjoinMembership_3 q hq) this
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 hq'
    have hsN : √N ^ 2 = N := Real.sq_sqrt inlInr
    have hs0 : 0 ≤ √N := Real.sqrt_nonneg N
    rcases le_or_gt (radius (z.shift intermediateFieldFrame)) (√N) with hle | hlt
    · have : radius (z.shift intermediateFieldFrame) ^ 2 ≤ N := by rw [← hsN]; exact pow_le_pow_left₀ hn0Impl hle 2
      have : 0 ≤ 2 * submoduleInProof_30 * D := by positivity
      push_cast at this ⊢
      nlinarith
    · have hsum : radius (z.shift intermediateFieldFrame) + √N ≤ 2 * submoduleInProof_30 := by linarith
      have hdiff : radius (z.shift intermediateFieldFrame) - √N ≤ D := by linarith
      have hfac : radius (z.shift intermediateFieldFrame) ^ 2 - N = (radius (z.shift intermediateFieldFrame) - √N) * (radius (z.shift intermediateFieldFrame) + √N) := by
        linear_combination hsN
      have : (radius (z.shift intermediateFieldFrame) - √N) * (radius (z.shift   intermediateFieldFrame) + √N) ≤ D * (2 * submoduleInProof_30) :=
        mul_le_mul hdiff hsum (by linarith) hD0
      have hR : (2 : ℝ) * ((2 * intermediateFieldFrame : ℕ) : ℝ) * D = D * (2 *        submoduleInProof_30) := by rw [sqrtCard_3]; ring
      rw [hR, hfac]
      exact this

end ArtinLSeries.NodeInterpolation
