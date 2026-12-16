import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace arithmeticCondition_125

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic (Space detIdentity fderivInProof endInProof_2 fderivInProof_2 tendstoGtAtTop_3 ContDiffHasCompactSupportCondition)

variable {n : ℕ}

lemma continuousGt_43 (g : Space n → ℂ) (hg : Continuous (fderiv ℝ g)) :
    Continuous (fun p : Space n × Space n => endInProof_2 g p.1 p.2) := by
  unfold endInProof_2; fun_prop

lemma continuousGtFderiv_5 (f : Space n → ℝ) (hf : Continuous (fderiv ℝ (fderiv ℝ f))) :
    Continuous (fun p : Space n × Space n => fderivInProof f p.1 p.2) := by
  unfold fderivInProof; fun_prop

lemma aEStronglyMeasurableGtVolume {E : Type} [TopologicalSpace E] (F : Space n → Space n → E)
    (hF : Continuous (fun p : Space n × Space n => F p.1 p.2)) {a : Space n → Space n}
    (ha : AEStronglyMeasurable a volume) : AEStronglyMeasurable (fun y => F y (a y)) volume :=
  hF.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk ha)

lemma contDiffGt_8 (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => (f z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

lemma continuousFderiv (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fderiv ℝ (fderiv ℝ f)) :=
  (contDiff_infty_iff_fderiv.1 hf).2.continuous_fderiv (by simp)

lemma normLeFderiv_3 (g : Space n → ℂ) (y v : Space n) : ‖endInProof_2 g y v‖ ≤ ‖fderiv ℝ g y‖ * ‖v‖ := by
  unfold endInProof_2
  have h1 := (fderiv ℝ g y).le_opNorm v
  have h2 := (fderiv ℝ g y).le_opNorm (Complex.I • v)
  have h3 : ‖(Complex.I • v : Space n)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h4 := norm_sub_le (fderiv ℝ g y v) (Complex.I * fderiv ℝ g y (Complex.I • v))
  rw [norm_mul, Complex.norm_I, one_mul] at h4
  rw [h3] at h2
  have h5 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [norm_div, h5, div_le_iff₀ (by norm_num)]
  linarith

lemma integrableInProof_13 {E : Type} [NormedAddCommGroup E] {R C : ℝ} (Q : Space n → ℝ)
    (hQ : Integrable Q) (g : Space n → E) (hg : AEStronglyMeasurable g volume)
    (hout : ∀ y, R < ‖y‖ → g y = 0) (hinImpl : ∀ y, ‖y‖ ≤ R → ‖g y‖ ≤ C * (1 + Q y)) :
    Integrable g := by
  have hI : Integrable ((closedBall (0 : Space n) R).indicator (fun y => C * (1 + Q y))) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    exact Integrable.const_mul
      ((integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).add hQ.integrableOn) C
  refine hI.mono' hg (Eventually.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ R
  · rw [indicator_of_mem (by simpa using hy)]
    exact hinImpl y hy
  · rw [hout y (lt_of_not_ge hy)]
    simp [indicator, hy]

lemma memLpInProof_8 {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {R C : ℝ}
    (h : Space n → F) (hh : MemLp h 2) (g : Space n → E) (hg : AEStronglyMeasurable g volume)
    (hout : ∀ y, R < ‖y‖ → g y = 0) (hinImpl : ∀ y, ‖y‖ ≤ R → ‖g y‖ ≤ C * ‖h y‖) :
    MemLp g 2 := by
  refine (hh.norm.const_smul |C|).of_le hg (Eventually.of_forall fun y => ?_)
  have hC : C * ‖h y‖ ≤ |C| * ‖h y‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_abs, abs_norm]
  by_cases hy : ‖y‖ ≤ R
  · exact (hinImpl y hy).trans hC
  · rw [hout y (lt_of_not_ge hy), norm_zero]; positivity

lemma normLeC_25 {E : Type} [NormedAddCommGroup E] (R : ℝ) (f : Space n → E) (hf : Continuous f) :
    ∃ c, 0 ≤ c ∧ ∀ y, ‖y‖ ≤ R → ‖f y‖ ≤ c := by
  obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : Space n) R).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max c 0, le_max_right _ _, fun y hy => (hc y (by simpa using hy)).trans (le_max_left _ _)⟩

lemma vanishingIdealIff (T E L M P Q Γ : ℝ) (B r : ℂ) (hs : T + E ≠ 0) (hPQ : P * Q = 1) (hΓ : T * Γ = 0) :
    (L - ((T + E)⁻¹ * M + -((T + E) ^ 2)⁻¹ * ‖r‖ ^ 2)) * ((T + E) * P) -
      (‖(Q : ℂ) * B + ((T + E)⁻¹ : ℝ) * r‖ ^ 2 + Γ / 2) * ((T + E) * P) =
    ((T * L - M) * P - T * ‖B‖ ^ 2 * Q - 2 * (B * conj r).re) +
      E * (L * P - ‖B‖ ^ 2 * Q - Γ / 2 * P) := by
  set s := T + E with hsdef
  set u := s⁻¹ with hudef
  have hu : u * s = 1 := inv_mul_cancel₀ hs
  have hu2 : (s ^ 2)⁻¹ = u ^ 2 := by rw [hudef, inv_pow]
  rw [hu2]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  linear_combination (-M * P - 2 * (B.re * r.re + B.im * r.im) * Q * P) * hu +
    (-s * (B.re * B.re + B.im * B.im) * Q - 2 * (B.re * r.re + B.im * r.im)) * hPQ +
    (-P / 2) * hΓ

end arithmeticCondition_125

namespace arithmeticCondition_125

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic (Space detIdentity fderivInProof endInProof_2 fderivInProof_2 tendstoGtAtTop_3 ContDiffHasCompactSupportCondition)

variable {n : ℕ}

lemma valueEqZero_1368 (g : Space n → ℂ) (y : Space n) : endInProof_2 g y 0 = 0 := by simp [endInProof_2]

lemma fderivEqZero_15 (f : Space n → ℝ) (y : Space n) : fderivInProof f y 0 = 0 := by simp [fderivInProof]

lemma xLePow_47 (x : ℝ) : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]

lemma derivEqAdd_2 (ε : ℝ) : deriv (fun t => Real.log (t + ε)) = fun t => (t + ε)⁻¹ :=
  funext fun t => by rw [deriv_comp_add_const Real.log ε t, Real.deriv_log]

lemma derivEqPow_4 (ε t : ℝ) : deriv (fun t => (t + ε)⁻¹) t = -((t + ε) ^ 2)⁻¹ := by
  have h := deriv_comp_add_const (fun x : ℝ => x⁻¹) ε t
  beta_reduce at h
  rw [h, deriv_inv]

lemma fderivIdentity_89 (evalEqPow : SchemeBranchSmoothCurveIntegralData) (φ τ : Space n → ℝ) (ε : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hτ : ContDiff ℝ ∞ τ) (hpos : ∀ z, 0 < τ z + ε) (y v : Space n) :
    fderivInProof (fun z => φ z - Real.log (τ z + ε)) y v =
      fderivInProof φ y v - ((τ y + ε)⁻¹ * fderivInProof τ y v + -((τ y + ε) ^ 2)⁻¹ * ‖fderivInProof_3 τ y v‖ ^ 2) := by
  have hg : ContDiff ℝ ∞ (fun z => Real.log (τ z + ε)) :=
    (hτ.add contDiff_const).log fun z => (hpos z).ne'
  have h1 := (evalEqPow.second.spaceContDiffAt n φ (fun z => Real.log (τ z + ε)) 0 y v
    (hφ.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))).2.1
  rw [h1]
  congr 1
  have hl : ContDiffAt ℝ 2 Real.log (τ y + ε) := Real.contDiffAt_log.2 (hpos y).ne'
  have hχ : ContDiffAt ℝ 2 (fun t => Real.log (t + ε)) (τ y) :=
    hl.comp (τ y) (contDiffAt_id.add contDiffAt_const)
  have h2 := evalEqPow.fderivInProof.2.2.1 (Space n) (fun t => Real.log (t + ε)) τ y v
    (hτ.contDiffAt.of_le (by simp)) hχ
  rw [derivEqAdd_2, derivEqPow_4] at h2
  exact h2

lemma logEqFderiv (evalEqPow : SchemeBranchSmoothCurveIntegralData) (φ τ : Space n → ℝ) (ε : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hτ : ContDiff ℝ ∞ τ) (hpos : ∀ z, 0 < τ z + ε) (y v : Space n) :
    endInProof_2 (fun z => ((φ z - Real.log (τ z + ε) : ℝ) : ℂ)) y v =
      fderivInProof_3 φ y v - (((τ y + ε)⁻¹ : ℝ) : ℂ) * fderivInProof_3 τ y v := by
  have hg : ContDiff ℝ ∞ (fun z => Real.log (τ z + ε)) :=
    (hτ.add contDiff_const).log fun z => (hpos z).ne'
  have e : (fun z => ((φ z - Real.log (τ z + ε) : ℝ) : ℂ)) =
      fun z => (φ z : ℂ) - (Real.log (τ z + ε) : ℂ) := funext fun z => by push_cast; ring
  rw [e, (evalEqPow.first.ring n _ _ y v ((contDiffGt_8 φ hφ).differentiable (by simp) y)
    ((contDiffGt_8 _ hg).differentiable (by simp) y)).2.2.1]
  have h3 := evalEqPow.first.real n (fun t => Real.log (t + ε)) τ y v (hτ.differentiable (by simp) y)
    ((differentiableAt_id.add_const ε).log (hpos y).ne')
  rw [derivEqAdd_2] at h3
  have h3Impl : endInProof_2 (fun z => ((Real.log (τ z + ε) : ℝ) : ℂ)) y v =
      (((τ y + ε)⁻¹ : ℝ) : ℂ) * fderivInProof_3 τ y v := h3
  rw [h3Impl]
  rfl

lemma expEqSum_3 (evalEqPow : SchemeBranchSmoothCurveIntegralData) (φ : Space n → ℝ) (α : Space n → Space n) (b θ : Space n → ℂ)
    (R : ℝ) (hφ : ContDiff ℝ ∞ φ) (hα : MemLp α 2) (hb : MemLp b 2)
    (hR : ∀ y, R < ‖y‖ → α y = 0 ∧ b y = 0)
    (hdivImpl : ArithmeticCondition_164 univ (fun y => Real.exp (-φ y) • α y) b) (hθ : ContDiffHasCompactSupportCondition univ θ) :
    ∫ y, ((Real.exp (φ y) : ℂ) * b y + fderivInProof_3 φ y (α y)) * θ y =
      -∫ y, ∑ j, α y j * endInProof_2 θ y (tendstoGtAtTop_3 j) := by
  have hE : ContDiff ℝ ∞ (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) :=
    contDiffGt_8 _ (Real.contDiff_exp.comp hφ)
  have hSecondIdentity := evalEqPow.second.parts n univ (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) θ 0 isOpen_univ
    hE.contDiffOn hθ
  have hDifferentiableAtEqDifferentiable : ContDiff ℝ ∞ θ := hθ.1
  have h1 := hdivImpl _ hSecondIdentity.1
  rw [Measure.restrict_univ] at h1
  beta_reduce at h1
  have hcoords : ∀ y v, endInProof_2 θ y v = ∑ j, v j * endInProof_2 θ y (tendstoGtAtTop_3 j) :=
    fun y v => (evalEqPow.first.coords n θ y v).1
  have hptImpl : ∀ y, ∑ j, (Real.exp (-φ y) • α y) j *
      endInProof_2 (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) y (tendstoGtAtTop_3 j) =
      ∑ j, α y j * endInProof_2 θ y (tendstoGtAtTop_3 j) + θ y * fderivInProof_3 φ y (α y) := by
    intro y
    have hm : ∀ v, endInProof_2 (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) y v =
        (Real.exp (φ y) : ℂ) * endInProof_2 θ y v + endInProof_2 (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) y v * θ y :=
      fun v => (evalEqPow.first.ring n _ θ y v (hE.differentiable (by simp) y)
        (hDifferentiableAtEqDifferentiable.differentiable (by simp) y)).2.2.2.2.1
    have hr : ∀ v, endInProof_2 (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) y v =
        (Real.exp (φ y) : ℂ) * fderivInProof_3 φ y v := fun v => by
      have := evalEqPow.first.real n Real.exp φ y v (hφ.differentiable (by simp) y)
        Real.differentiableAt_exp
      rw [Real.deriv_exp] at this
      exact this
    have hc : fderivInProof_3 φ y (α y) = ∑ j, α y j * fderivInProof_3 φ y (tendstoGtAtTop_3 j) :=
      (evalEqPow.first.coords n (fun z => (φ z : ℂ)) y (α y)).1
    have hexpImpl : ((Real.exp (-φ y) : ℝ) : ℂ) * ((Real.exp (φ y) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    simp only [hm, hr, Pi.smul_apply, Complex.real_smul]
    rw [hc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (α y j * endInProof_2 θ y (tendstoGtAtTop_3 j) +
      α y j * fderivInProof_3 φ y (tendstoGtAtTop_3 j) * θ y) * hexpImpl
  have hS : ∀ y, ∑ j, α y j * endInProof_2 θ y (tendstoGtAtTop_3 j) = endInProof_2 θ y (α y) := fun y => (hcoords y _).symm
  set Q : Space n → ℝ := fun y => ‖α y‖ ^ 2 + ‖b y‖ ^ 2 with hQEqAdd
  have hQ : Integrable Q := ((memLp_two_iff_integrable_sq_norm hα.aestronglyMeasurable).1 hα).add
    ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).1 hb)
  have ha1Impl : ∀ y, ‖α y‖ ≤ 1 + Q y := fun y => by
    have := xLePow_47 ‖α y‖; have := sq_nonneg ‖b y‖; simp only [hQEqAdd]; linarith
  have hb1 : ∀ y, ‖b y‖ ≤ 1 + Q y := fun y => by
    have := xLePow_47 ‖b y‖; have := sq_nonneg ‖α y‖; simp only [hQEqAdd]; linarith
  have hContinuousIdentity_18 : Continuous (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) := hSecondIdentity.1.1.continuous
  obtain ⟨k1Impl, hk1Impl, hk1'⟩ := normLeC_25 R _ hContinuousIdentity_18
  obtain ⟨k2Impl, hk2Impl, hMapMulIdentity_2⟩ := normLeC_25 R _ hDifferentiableAtEqDifferentiable.continuous
  obtain ⟨k3, hk3, hAddEqHk⟩ := normLeC_25 R _ (hφ.continuous_fderiv (by simp))
  obtain ⟨k4, hPowLeT_2, hContinuousFderiv⟩ := normLeC_25 R _ (hDifferentiableAtEqDifferentiable.continuous_fderiv (by simp))
  have hI1 : Integrable (fun y => b y * (((Real.exp (φ y) : ℝ) : ℂ) * θ y)) := by
    refine integrableInProof_13 (R := R) (C := k1Impl) Q hQ _
      (hb.aestronglyMeasurable.mul hContinuousIdentity_18.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2]) (fun y hy => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hk1' y hy) (hb1 y) (norm_nonneg _) hk1Impl
  have hContinuousIdentity_5 : Continuous (fun p : Space n × Space n => fderivInProof_3 φ p.1 p.2) :=
    continuousGt_43 _ ((contDiffGt_8 φ hφ).continuous_fderiv (by simp))
  have hI2 : Integrable (fun y => θ y * fderivInProof_3 φ y (α y)) := by
    refine integrableInProof_13 (R := R) (C := k2Impl * k3) Q hQ _ (by
        have h1 := aEStronglyMeasurableGtVolume (fderivInProof_3 φ) hContinuousIdentity_5 hα.aestronglyMeasurable
        exact hDifferentiableAtEqDifferentiable.continuous.aestronglyMeasurable.mul h1)
      (fun y hy => by simp [(hR y hy).1, fderivInProof_3, valueEqZero_1368]) (fun y hy => ?_)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (hMapMulIdentity_2 y hy) ?_ (norm_nonneg _) hk2Impl
    calc ‖fderivInProof_3 φ y (α y)‖ ≤ ‖fderiv ℝ φ y‖ * ‖α y‖ := (evalEqPow.first.bound n φ y (α y) 0).1
      _ ≤ k3 * (1 + Q y) := mul_le_mul (hAddEqHk y hy) (ha1Impl y) (norm_nonneg _) hk3
  have powIdentity_9 : Integrable (fun y => ∑ j, α y j * endInProof_2 θ y (tendstoGtAtTop_3 j)) := by
    refine Integrable.congr ?_ (Eventually.of_forall fun y => (hS y).symm)
    refine integrableInProof_13 (R := R) (C := k4) Q hQ _
      (aEStronglyMeasurableGtVolume (endInProof_2 θ) (continuousGt_43 θ (hDifferentiableAtEqDifferentiable.continuous_fderiv (by simp))) hα.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, valueEqZero_1368]) (fun y hy => ?_)
    exact (normLeFderiv_3 θ y (α y)).trans (mul_le_mul (hContinuousFderiv y hy) (ha1Impl y) (norm_nonneg _) hPowLeT_2)
  have hClsBound : ∀ y, ((Real.exp (φ y) : ℂ) * b y + fderivInProof_3 φ y (α y)) * θ y =
      b y * (((Real.exp (φ y) : ℝ) : ℂ) * θ y) + θ y * fderivInProof_3 φ y (α y) := fun y => by ring
  rw [integral_congr_ae (Eventually.of_forall hClsBound), integral_add hI1 hI2, h1,
    integral_congr_ae (Eventually.of_forall hptImpl)]
  rw [integral_add powIdentity_9 hI2]
  ring

end arithmeticCondition_125

namespace arithmeticCondition_125

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic (Space detIdentity fderivInProof endInProof_2 fderivInProof_2 tendstoGtAtTop_3 ContDiffHasCompactSupportCondition)

theorem rangeEqIdeal : ArithmeticCondition_394 := by
  intro evalEqPow hW n φ τ α b γ R hφ hτ inlInProof_57 hα hb hγ hR inrInrInl hFderivIdentity_3 hdivImpl
  have hAestronglyMeasurableIdentity := hα.aestronglyMeasurable
  have hbmImpl := hb.aestronglyMeasurable
  have hIsIntegralIdentity_6 : Integrable (fun y => ‖α y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm hAestronglyMeasurableIdentity).1 hα
  have hbiImpl : Integrable (fun y => ‖b y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm hbmImpl).1 hb
  have hIntegrableIdentity_11 : Integrable (fun y => ∑ j, ∑ k, ‖γ j k y‖ ^ 2) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (memLp_two_iff_integrable_sq_norm (hγ j k).aestronglyMeasurable).1 (hγ j k)
  set Q : Space n → ℝ := fun y => ‖α y‖ ^ 2 + ‖b y‖ ^ 2 + ∑ j, ∑ k, ‖γ j k y‖ ^ 2 with hQEqAdd
  have hQ : Integrable Q := (hIsIntegralIdentity_6.add hbiImpl).add hIntegrableIdentity_11
  have hValueNonneg_44 : ∀ y, 0 ≤ ∑ j, ∑ k, ‖γ j k y‖ ^ 2 := fun y =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hA : ∀ y, ‖α y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖b y‖; have := hValueNonneg_44 y; simp only [hQEqAdd]; linarith
  have hB : ∀ y, ‖b y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖α y‖; have := hValueNonneg_44 y; simp only [hQEqAdd]; linarith
  have hG : ∀ y, ∑ j, ∑ k, ‖γ j k y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖α y‖; have := sq_nonneg ‖b y‖; simp only [hQEqAdd]; linarith
  have hAB : ∀ y, ‖b y‖ * ‖α y‖ ≤ 1 + Q y := fun y => by
    have := hValueNonneg_44 y; simp only [hQEqAdd]; nlinarith [sq_nonneg (‖α y‖ - ‖b y‖)]
  have hφ2 := continuousFderiv φ hφ
  have hτ2 := continuousFderiv τ hτ
  have hPc : Continuous (fun y => Real.exp (-φ y)) := Real.continuous_exp.comp hφ.continuous.neg
  have hEcImpl : Continuous (fun y => Real.exp (φ y)) := Real.continuous_exp.comp hφ.continuous
  obtain ⟨c1, hc1, hOneLeC_3⟩ := normLeC_25 R _ hφ2
  obtain ⟨c2, hc2Impl, hC2NeNonZeroDivisors⟩ := normLeC_25 R _ hτ2
  obtain ⟨c3Impl, hc3, hSingle⟩ := normLeC_25 R _ (hτ.continuous_fderiv (by simp))
  obtain ⟨ofNatCond, hc4Impl, hBaseChangeEqAlgebraMap_2⟩ := normLeC_25 R _ hτ.continuous
  obtain ⟨ofNatCond_2, complexInProof_9, hRecInlEqMulLeMulOfNonnegRight⟩ := normLeC_25 R _ hEcImpl
  obtain ⟨dvdRflAlg, hc6Impl, hBaseChangeEqAlgebraMap_3⟩ := normLeC_25 R _ hPc
  have hInjectiveEqRingHom : ∀ y, ‖y‖ ≤ R → |τ y| ≤ ofNatCond := fun y hy => by
    have := hBaseChangeEqAlgebraMap_2 y hy; rwa [Real.norm_eq_abs] at this
  have hPb : ∀ y, ‖y‖ ≤ R → Real.exp (-φ y) ≤ dvdRflAlg := fun y hy => by
    have := hBaseChangeEqAlgebraMap_3 y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have hEb : ∀ y, ‖y‖ ≤ R → Real.exp (φ y) ≤ ofNatCond_2 := fun y hy => by
    have := hRecInlEqMulLeMulOfNonnegRight y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have hLbImpl : ∀ y, ‖y‖ ≤ R → |fderivInProof φ y (α y)| ≤ c1 * ‖α y‖ ^ 2 := fun y hy =>
    (evalEqPow.second.spaceInProof_2 n φ φ y (α y)).1.trans
      (mul_le_mul_of_nonneg_right (hOneLeC_3 y hy) (sq_nonneg _))
  have hMb : ∀ y, ‖y‖ ≤ R → |fderivInProof τ y (α y)| ≤ c2 * ‖α y‖ ^ 2 := fun y hy =>
    (evalEqPow.second.spaceInProof_2 n τ τ y (α y)).1.trans
      (mul_le_mul_of_nonneg_right (hC2NeNonZeroDivisors y hy) (sq_nonneg _))
  have depGt_2 : ∀ y, ‖y‖ ≤ R → ‖fderivInProof_3 τ y (α y)‖ ≤ c3Impl * ‖α y‖ := fun y hy =>
    (evalEqPow.first.bound n τ y (α y) 0).1.trans
      (mul_le_mul_of_nonneg_right (hSingle y hy) (norm_nonneg _))
  have hLLeM := aEStronglyMeasurableGtVolume (fderivInProof φ) (continuousGtFderiv_5 φ hφ2) hAestronglyMeasurableIdentity
  have monicInProof_38 := aEStronglyMeasurableGtVolume (fderivInProof τ) (continuousGtFderiv_5 τ hτ2) hAestronglyMeasurableIdentity
  have hrm := aEStronglyMeasurableGtVolume (fderivInProof_3 τ)
    (continuousGt_43 _ ((contDiffGt_8 τ hτ).continuous_fderiv (by simp))) hAestronglyMeasurableIdentity
  have i1Impl : Integrable (fun y => τ y * fderivInProof φ y (α y) * Real.exp (-φ y)) := by
    refine integrableInProof_13 (R := R) (C := ofNatCond * c1 * dvdRflAlg) Q hQ _
      ((hτ.continuous.aestronglyMeasurable.mul hLLeM).mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, fderivEqZero_15]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |τ y| * |fderivInProof φ y (α y)| * Real.exp (-φ y) ≤ ofNatCond * (c1 * ‖α y‖ ^ 2) * dvdRflAlg :=
          mul_le_mul (mul_le_mul (hInjectiveEqRingHom y hy) (hLbImpl y hy) (abs_nonneg _) hc4Impl) (hPb y hy)
            (Real.exp_pos _).le (mul_nonneg hc4Impl (mul_nonneg hc1 (sq_nonneg _)))
      _ = ofNatCond * c1 * dvdRflAlg * ‖α y‖ ^ 2 := by ring
      _ ≤ ofNatCond * c1 * dvdRflAlg * (1 + Q y) :=
          mul_le_mul_of_nonneg_left (hA y) (mul_nonneg (mul_nonneg hc4Impl hc1) hc6Impl)
  have i2Impl : Integrable (fun y => fderivInProof τ y (α y) * Real.exp (-φ y)) := by
    refine integrableInProof_13 (R := R) (C := c2 * dvdRflAlg) Q hQ _ (monicInProof_38.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, fderivEqZero_15]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |fderivInProof τ y (α y)| * Real.exp (-φ y) ≤ (c2 * ‖α y‖ ^ 2) * dvdRflAlg :=
          mul_le_mul (hMb y hy) (hPb y hy) (Real.exp_pos _).le (mul_nonneg hc2Impl (sq_nonneg _))
      _ = c2 * dvdRflAlg * ‖α y‖ ^ 2 := by ring
      _ ≤ c2 * dvdRflAlg * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg hc2Impl hc6Impl)
  have i3Impl : Integrable (fun y => τ y * ‖b y‖ ^ 2 * Real.exp (φ y)) := by
    refine integrableInProof_13 (R := R) (C := ofNatCond * ofNatCond_2) Q hQ _
      ((hτ.continuous.aestronglyMeasurable.mul (hbmImpl.norm.pow 2)).mul hEcImpl.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sq_nonneg ‖b y‖)]
    calc |τ y| * ‖b y‖ ^ 2 * Real.exp (φ y) ≤ ofNatCond * ‖b y‖ ^ 2 * ofNatCond_2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hInjectiveEqRingHom y hy) (sq_nonneg _)) (hEb y hy)
            (Real.exp_pos _).le (mul_nonneg hc4Impl (sq_nonneg _))
      _ = ofNatCond * ofNatCond_2 * ‖b y‖ ^ 2 := by ring
      _ ≤ ofNatCond * ofNatCond_2 * (1 + Q y) := mul_le_mul_of_nonneg_left (hB y) (mul_nonneg hc4Impl complexInProof_9)
  have i4Impl : Integrable (fun y => (b y * conj (fderivInProof_3 τ y (α y))).re) := by
    refine integrableInProof_13 (R := R) (C := c3Impl) Q hQ _
      (Complex.continuous_re.comp_aestronglyMeasurable
        (hbmImpl.mul (Complex.continuous_conj.comp_aestronglyMeasurable hrm)))
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs]
    calc |(b y * conj (fderivInProof_3 τ y (α y))).re| ≤ ‖b y * conj (fderivInProof_3 τ y (α y))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖b y‖ * ‖fderivInProof_3 τ y (α y)‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖b y‖ * (c3Impl * ‖α y‖) := mul_le_mul_of_nonneg_left (depGt_2 y hy) (norm_nonneg _)
      _ = c3Impl * (‖b y‖ * ‖α y‖) := by ring
      _ ≤ c3Impl * (1 + Q y) := mul_le_mul_of_nonneg_left (hAB y) hc3
  have powBoundInProof_12 : Integrable (fun y => fderivInProof φ y (α y) * Real.exp (-φ y)) := by
    refine integrableInProof_13 (R := R) (C := c1 * dvdRflAlg) Q hQ _ (hLLeM.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, fderivEqZero_15]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |fderivInProof φ y (α y)| * Real.exp (-φ y) ≤ (c1 * ‖α y‖ ^ 2) * dvdRflAlg :=
          mul_le_mul (hLbImpl y hy) (hPb y hy) (Real.exp_pos _).le (mul_nonneg hc1 (sq_nonneg _))
      _ = c1 * dvdRflAlg * ‖α y‖ ^ 2 := by ring
      _ ≤ c1 * dvdRflAlg * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg hc1 hc6Impl)
  have powDivisibility : Integrable (fun y => ‖b y‖ ^ 2 * Real.exp (φ y)) := by
    refine integrableInProof_13 (R := R) (C := ofNatCond_2) Q hQ _
      ((hbmImpl.norm.pow 2).mul hEcImpl.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg ‖b y‖)]
    calc ‖b y‖ ^ 2 * Real.exp (φ y) ≤ (1 + Q y) * ofNatCond_2 :=
          mul_le_mul (hB y) (hEb y hy) (Real.exp_pos _).le (by linarith [hB y, sq_nonneg ‖b y‖])
      _ = ofNatCond_2 * (1 + Q y) := by ring
  have mulLePow_6 : Integrable (fun y => (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 * Real.exp (-φ y)) := by
    refine integrableInProof_13 (R := R) (C := dvdRflAlg) Q hQ _
      ((hIntegrableIdentity_11.div_const 2).aestronglyMeasurable.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.2]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (hValueNonneg_44 y) zero_le_two)
      (Real.exp_pos _).le)]
    nlinarith [mul_le_mul_of_nonneg_left (hPb y hy) (hValueNonneg_44 y),
      mul_le_mul_of_nonneg_right (hG y) hc6Impl, Real.exp_pos (-φ y), hValueNonneg_44 y]
  set D : Space n → ℝ := fun y => polynomialMvPolynomial_2 τ φ y (α y) (b y) with denInProof_12
  set Y : Space n → ℝ := fun y => fderivInProof φ y (α y) * Real.exp (-φ y) - ‖b y‖ ^ 2 * Real.exp (φ y) -
    (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 * Real.exp (-φ y) with hAlgebraMapEqAeval
  have hDi : Integrable D := by
    refine (((i1Impl.sub i2Impl).sub i3Impl).sub (i4Impl.const_mul 2)).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, denInProof_12, polynomialMvPolynomial_2]
    ring
  have hBallMembership_6 : Integrable Y := ((powBoundInProof_12.sub powDivisibility).sub mulLePow_6).congr (Eventually.of_forall fun y => rfl)
  have hContinuousIdentity_27 : Continuous (fun p : Space n × Space n => fderivInProof_3 φ p.1 p.2) :=
    continuousGt_43 _ ((contDiffGt_8 φ hφ).continuous_fderiv (by simp))
  obtain ⟨dvdRflMk, hc7, hContinuousFderiv_2⟩ := normLeC_25 R _ (hφ.continuous_fderiv (by simp))
  set β : Space n → ℂ := fun y => ((Real.exp (φ y) : ℝ) : ℂ) * b y + fderivInProof_3 φ y (α y) with hAddIdentity_9
  have hβ : MemLp β 2 := by
    have h1 : MemLp (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * b y) 2 :=
      memLpInProof_8 (R := R) (C := ofNatCond_2) b hb _
        ((Complex.continuous_ofReal.comp hEcImpl).aestronglyMeasurable.mul hbmImpl)
        (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hEb y hy) (norm_nonneg _))
    have h2 : MemLp (fun y => fderivInProof_3 φ y (α y)) 2 :=
      memLpInProof_8 (R := R) (C := dvdRflMk) α hα _ (aEStronglyMeasurableGtVolume (fderivInProof_3 φ) hContinuousIdentity_27 hAestronglyMeasurableIdentity)
        (fun y hy => by simp [(hR y hy).1, fderivInProof_3, valueEqZero_1368])
        (fun y hy => (evalEqPow.first.bound n φ y (α y) 0).1.trans
          (mul_le_mul_of_nonneg_right (hContinuousFderiv_2 y hy) (norm_nonneg _)))
    exact h1.add h2
  have hα' : ∀ j, MemLp (fun y => α y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hα
  have hsupp : ∀ y, R < ‖y‖ → β y = 0 ∧ ∀ j, α y j = 0 ∧ ∀ k, γ j k y = 0 := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hR y hy
    exact ⟨by simp [hAddIdentity_9, h1, h2, fderivInProof_3, valueEqZero_1368], fun j => ⟨by simp [h1], fun k => h3 j k⟩⟩
  have fderivInProof_21 : ∀ θ, ContDiffHasCompactSupportCondition univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α y j * endInProof_2 θ y (tendstoGtAtTop_3 j) ∧
      ∀ j k, ∫ y, γ j k y * θ y =
        -∫ y, (α y k * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - α y j * fderivInProof_2 θ y (tendstoGtAtTop_3 k)) := by
    intro θ hθ
    refine ⟨expEqSum_3 evalEqPow φ α b θ R hφ hα hb (fun y hy => ⟨(hR y hy).1, (hR y hy).2.1⟩) hdivImpl hθ,
      fun j k => ?_⟩
    have h := hFderivIdentity_3 θ hθ j k
    rw [Measure.restrict_univ] at h
    exact h
  have step : ∀ ε > (0 : ℝ), ∫ y, D y ≤ -(ε * ∫ y, Y y) := by
    intro ε hε
    have hpos : ∀ z, 0 < τ z + ε := fun z => by linarith [inlInProof_57 z]
    obtain ⟨ψ, hDerivativeEqPow⟩ : ∃ ψ : Space n → ℝ, ψ = fun z => φ z - Real.log (τ z + ε) := ⟨_, rfl⟩
    have hψ : ContDiff ℝ ∞ ψ := by
      rw [hDerivativeEqPow]; exact hφ.sub ((hτ.add contDiff_const).log fun z => (hpos z).ne')
    set fL : Space n → ℝ := fun y => fderivInProof ψ y (α y) * Real.exp (-ψ y) with spaceFderiv
    set submoduleZMod_10 : Space n → ℝ := fun y => (‖β y - ∑ j, endInProof_2 (fun z => (ψ z : ℂ)) y (tendstoGtAtTop_3 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-ψ y) with expInProof_167
    have withTopInProof_5 : ∫ y, fL y ≤ ∫ y, submoduleZMod_10 y := hW n ψ (fun j y => α y j) β γ R hψ hα' hβ hγ hsupp fderivInProof_21
    have hptImpl : ∀ y, fL y - submoduleZMod_10 y = D y + ε * Y y := by
      intro y
      have hsum : ∑ j, endInProof_2 (fun z => (ψ z : ℂ)) y (tendstoGtAtTop_3 j) * α y j =
          endInProof_2 (fun z => (ψ z : ℂ)) y (α y) := by
        rw [(evalEqPow.first.coords n _ y (α y)).1]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hexpImpl : Real.exp (-ψ y) = (τ y + ε) * Real.exp (-φ y) := by
        rw [hDerivativeEqPow, show -(φ y - Real.log (τ y + ε)) = Real.log (τ y + ε) + -φ y by ring,
          Real.exp_add, Real.exp_log (hpos y)]
      have hdel : endInProof_2 (fun z => (ψ z : ℂ)) y (α y) =
          fderivInProof_3 φ y (α y) - (((τ y + ε)⁻¹ : ℝ) : ℂ) * fderivInProof_3 τ y (α y) := by
        rw [hDerivativeEqPow]; exact logEqFderiv evalEqPow φ τ ε hφ hτ hpos y (α y)
      have hBallMembership_4 : fderivInProof ψ y (α y) = fderivInProof φ y (α y) - ((τ y + ε)⁻¹ * fderivInProof τ y (α y) +
          -((τ y + ε) ^ 2)⁻¹ * ‖fderivInProof_3 τ y (α y)‖ ^ 2) := by
        rw [hDerivativeEqPow]; exact fderivIdentity_89 evalEqPow φ τ ε hφ hτ hpos y (α y)
      have houseInProof_10 : β y - (fderivInProof_3 φ y (α y) - (((τ y + ε)⁻¹ : ℝ) : ℂ) * fderivInProof_3 τ y (α y)) =
          ((Real.exp (φ y) : ℝ) : ℂ) * b y + (((τ y + ε)⁻¹ : ℝ) : ℂ) * fderivInProof_3 τ y (α y) := by
        simp only [hAddIdentity_9]; ring
      have hPQ : Real.exp (-φ y) * Real.exp (φ y) = 1 := by rw [← Real.exp_add]; simp
      have hΓ : τ y * (∑ j, ∑ k, ‖γ j k y‖ ^ 2) = 0 := by
        by_cases h : τ y = 0
        · rw [h, zero_mul]
        · simp [inrInrInl y h]
      simp only [spaceFderiv, expInProof_167]
      rw [hsum, hdel, houseInProof_10, hBallMembership_4, hexpImpl]
      exact vanishingIdealIff (τ y) ε (fderivInProof φ y (α y)) (fderivInProof τ y (α y)) (Real.exp (-φ y)) (Real.exp (φ y))
        (∑ j, ∑ k, ‖γ j k y‖ ^ 2) (b y) (fderivInProof_3 τ y (α y)) (hpos y).ne' hPQ hΓ
    have hContDiffAtIdentity_2 := continuousFderiv ψ hψ
    have finsuppSingle_55 : Continuous (fun y => Real.exp (-ψ y)) := Real.continuous_exp.comp hψ.continuous.neg
    obtain ⟨d1, hd1Impl, hFinrankEqFinrankPos⟩ := normLeC_25 R _ hContDiffAtIdentity_2
    obtain ⟨d2, hd2Impl, hAevalNeRightNeZeroOfMul⟩ := normLeC_25 R _ finsuppSingle_55
    have hFLNePolynomial : Integrable fL := by
      refine integrableInProof_13 (R := R) (C := d1 * d2) Q hQ _
        ((aEStronglyMeasurableGtVolume (fderivInProof ψ) (continuousGtFderiv_5 ψ hContDiffAtIdentity_2) hAestronglyMeasurableIdentity).mul finsuppSingle_55.aestronglyMeasurable)
        (fun y hy => by simp [spaceFderiv, (hR y hy).1, fderivEqZero_15]) (fun y hy => ?_)
      simp only [spaceFderiv]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |fderivInProof ψ y (α y)| ≤ d1 * ‖α y‖ ^ 2 := (evalEqPow.second.spaceInProof_2 n ψ ψ y (α y)).1.trans
        (mul_le_mul_of_nonneg_right (hFinrankEqFinrankPos y hy) (sq_nonneg _))
      have h2 : Real.exp (-ψ y) ≤ d2 := by
        have := hAevalNeRightNeZeroOfMul y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
      calc |fderivInProof ψ y (α y)| * Real.exp (-ψ y) ≤ (d1 * ‖α y‖ ^ 2) * d2 :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg hd1Impl (sq_nonneg _))
        _ = d1 * d2 * ‖α y‖ ^ 2 := by ring
        _ ≤ d1 * d2 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg hd1Impl hd2Impl)
    have hfR : Integrable submoduleZMod_10 := by
      refine (hFLNePolynomial.sub (hDi.add (hBallMembership_6.const_mul ε))).congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith [hptImpl y]
    have e1 : ∫ y, D y = ∫ y, ((fL y - submoduleZMod_10 y) - ε * Y y) :=
      integral_congr_ae (Eventually.of_forall fun y => by simp only; linarith [hptImpl y])
    have e2 := integral_sub (hFLNePolynomial.sub hfR) (hBallMembership_6.const_mul ε)
    have e3Impl := integral_sub hFLNePolynomial hfR
    try simp only [Pi.sub_apply] at e2
    rw [e1, e2, e3Impl, integral_const_mul]
    linarith
  refine ⟨hDi, ?_⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hq : 0 < |∫ y, Y y| + 1 := by positivity
  have h1 := step (δ / (|∫ y, Y y| + 1)) (by positivity)
  have h2 : -(δ / (|∫ y, Y y| + 1) * ∫ y, Y y) ≤ δ := by
    rw [div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (∫ y, Y y)) hδ.le]
  linarith

end arithmeticCondition_125

theorem arithmeticCondition_125 : ArithmeticCondition_394 := by
  exact arithmeticCondition_125.rangeEqIdeal

end Arithmetic.MilnorWood.L2Extension
