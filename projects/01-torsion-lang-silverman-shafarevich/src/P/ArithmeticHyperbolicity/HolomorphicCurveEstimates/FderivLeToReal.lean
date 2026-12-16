import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.FderivEqZero
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.BallLeENNReal3

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace Arithmetic.Hyperbolic.ContinuousOfLpLintegralMulLeLpMulTheory

open TsupportFderivApplySubsetTsupportTheory InteriorMonoTendstoLintegralOfTheory

variable {n : ℕ}

private lemma continuousInProof_71 {E : Type*} [NormedAddCommGroup E] {Ω K : Set (Space n)}
    {f : Space n → E} (mvPowerSeriesPderiv : IsOpen Ω) (hK : IsCompact K) (hKInclusion_2 : K ⊆ Ω) (hf : ContinuousOn f Ω)
    (h0 : ∀ y ∉ K, f y = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hf.continuousAt (mvPowerSeriesPderiv.mem_nhds hy)
  · have hIsIntegralIdentity : y ∉ K := fun h => hy (hKInclusion_2 h)
    have : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hIsIntegralIdentity] with z hz using h0 z hz
    exact continuousAt_const.congr this.symm

private lemma memLpVolume {E : Type*} [NormedAddCommGroup E] {Ω K : Set (Space n)}
    {f : Space n → E} (p : ENNReal) (mvPowerSeriesPderiv : IsOpen Ω) (hK : IsCompact K) (hKInclusion_2 : K ⊆ Ω)
    (hf : ContinuousOn f Ω) (h0 : ∀ y ∉ K, f y = 0) : MemLp f p volume :=
  (continuousInProof_71 mvPowerSeriesPderiv hK hKInclusion_2 hf h0).memLp_of_hasCompactSupport (HasCompactSupport.intro hK h0)

private lemma continuousOnGtFderiv_6 {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {g : Space n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : Space n) : ContinuousOn (fun y => fderivInProof_2 g y v) Ω := by
  have h := hg.continuousOn_fderiv_of_isOpen mvPowerSeriesPderiv (by simp)
  unfold fderivInProof_2
  fun_prop

private lemma continuousOnGtClosedBall {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {g : Space n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : Space n) : ContinuousOn (fun y => endInProof_2 g y v) Ω := by
  have h := hg.continuousOn_fderiv_of_isOpen mvPowerSeriesPderiv (by simp)
  unfold endInProof_2
  fun_prop


private lemma fderivEqZero_5 {θ : Space n → ℂ} (y : Space n) (hy : y ∉ tsupport θ) (v : Space n) :
    fderivInProof_2 θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  simp [fderivInProof_2, this]

private lemma valueEqZero_425 {θ : Space n → ℂ} (y : Space n) (hy : y ∉ tsupport θ) (v : Space n) :
    endInProof_2 θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  simp [endInProof_2, this]

private lemma expIdentity_259 (x : ℝ) (z : ℂ) :
    ‖(Real.exp (x / 2) : ℂ) * z‖ ^ 2 = Real.exp x * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

private lemma expEqOne_39 (x : ℝ) :
    (Real.exp (x / 2) : ℂ) * (Real.exp (-x / 2) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero,
    Complex.ofReal_one]

private lemma expEqOne_27 (x : ℝ) :
    (Real.exp (-x / 2) : ℂ) * (Real.exp (x / 2) : ℂ) = 1 := by
  rw [mul_comm, expEqOne_39]

private lemma memLpInProof_6 {μ : Measure (Space n)} {f : Space n → EuclideanSpace ℂ (Fin n)}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂μ < ⊤) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf).2
    ⟨hf.norm.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).2 h⟩

private lemma euclideanSpaceLtTop {μ : Measure (Space n)} (X : Lp (EuclideanSpace ℂ (Fin n)) 2 μ) :
    ∫⁻ y, ENNReal.ofReal (‖(X : Space n → EuclideanSpace ℂ (Fin n)) y‖ ^ 2) ∂μ < ⊤ := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable X)).1 (Lp.memLp X)
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).1 h.2

private lemma addIdentity_347 (g : Space n → ℂ) (y u v : Space n) : fderivInProof_2 g y (u + v) = fderivInProof_2 g y u + fderivInProof_2 g y v := by
  simp only [fderivInProof_2, smul_add, map_add]
  ring

private lemma starRingEndIdentity_8 (g : Space n → ℂ) (y : Space n) (c : ℂ) (v : Space n) :
    fderivInProof_2 g y (c • v) = conj c * fderivInProof_2 g y v := by
  have key : ∀ w : Space n, c • w = c.re • w + c.im • (I • w) := by
    intro w
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hI : I • (c • v) = c.re • (I • v) - c.im • v := by
    rw [smul_comm, key (I • v), smul_smul, I_mul_I, neg_one_smul]
    simp only [smul_neg]
    abel
  simp only [fderivInProof_2]
  rw [hI, key v]
  simp only [map_add, map_sub, map_smul, Complex.real_smul]
  rw [show conj c = (c.re : ℂ) - c.im * I from by apply Complex.ext <;> simp]
  ring_nf
  rw [I_sq]
  ring

private lemma fderivEqZero_12 (g : Space n → ℂ) (y : Space n) : fderivInProof_2 g y 0 = 0 := by
  simp [fderivInProof_2]

private lemma starRingEndIdentity_5 (g : Space n → ℂ) (y v : Space n) :
    fderivInProof_2 g y v = ∑ i, conj (v i) * fderivInProof_2 g y (tendstoGtAtTop_3 i) := by
  have hvImpl : v = ∑ i, v i • tendstoGtAtTop_3 i := by
    ext j
    simp [tendstoGtAtTop_3, Pi.single_apply, Finset.sum_apply]
  have hsum : ∀ s : Finset (Fin n), fderivInProof_2 g y (∑ i ∈ s, v i • tendstoGtAtTop_3 i) = ∑ i ∈ s, conj (v i) * fderivInProof_2 g y (tendstoGtAtTop_3 i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [fderivEqZero_12]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, addIdentity_347, starRingEndIdentity_8, ih]
  conv_lhs => rw [hvImpl]
  exact hsum _

set_option maxHeartbeats 800000 in
theorem fderivLeToReal (hW : SpaceContDiffCondition) {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω)
    {g : Space n → ℂ} {F φ₀ φ ψ : Space n → ℝ} (hD : ContDiffOnContinuousOnCondition Ω g F φ₀) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hBallMembership_4 : ∀ y ∈ Ω, ∀ v, fderivInProof φ₀ y v + 2 * detIdentity (fun j => endInProof_2 (fun z => (ψ z : ℂ)) y (tendstoGtAtTop_3 j)) * detIdentity v ≤
      fderivInProof φ y v)
    (η : ℕ → Space n → ℝ) (b : ℝ) (hη : ∀ k, ContDiffHasCompactSupportCondition Ω fun z => (η k z : ℂ))
    (hIccMembership_2 : ∀ k z, η k z ∈ Icc (0 : ℝ) 1)
    (fderivInProof_23 : ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧
      ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1)
    (hf : eNNRealLeMetric Ω (fun y => detIdentity fun j => fderivInProof_2 g y (tendstoGtAtTop_3 j)) (φ - ψ) < ⊤)
    (hM : eNNRealLeMetric Ω F (φ - 2 • ψ) < ⊤) (θ : Fin n → Space n → ℂ) (hθ : ∀ j, ContDiffHasCompactSupportCondition Ω (θ j)) :
    ‖∑ j, ∫ y, fderivInProof_2 g y (tendstoGtAtTop_3 j) * θ j y‖ ^ 2 ≤ 2 * (eNNRealLeMetric Ω F (φ - 2 • ψ)).toReal *
      ∫ y in Ω, ‖∑ j, fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) := by
  classical
  have measurableSetInProof_36 : MeasurableSet Ω := mvPowerSeriesPderiv.measurableSet
  obtain ⟨hgs, contDiffOnInProof_11, hFc, hcomapEq⟩ := hD
  set w₂ : Space n → ℝ := fun y => φ y - ψ y with spaceInProof_41
  have hw₂ : ContinuousOn w₂ Ω := hφ.continuousOn.sub hψ.continuousOn
  set K : Set (Space n) := ⋃ j, tsupport (θ j) with hLogIdentity_4
  have hK : IsCompact K := isCompact_iUnion fun j => (hθ j).2.1
  have hKInclusion_2 : K ⊆ Ω := iUnion_subset fun j => (hθ j).2.2
  let vec : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n) := WithLp.toLp 2
  set stepSub : Space n → EuclideanSpace ℂ (Fin n) :=
    fun y => vec fun i => (Real.exp (-(w₂ y) / 2) : ℂ) * fderivInProof_2 g y (tendstoGtAtTop_3 i) with vecExp_3
  have hContinuousOnEqBy_6 : ContinuousOn stepSub Ω := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    exact (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hw₂.neg.div_const 2))).mul (continuousOnGtFderiv_6 mvPowerSeriesPderiv hgs _)
  have hfv : MemLp stepSub 2 (volume.restrict Ω) := by
    refine memLpInProof_6 (hContinuousOnEqBy_6.aestronglyMeasurable measurableSetInProof_36) ?_
    refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSetInProof_36 fun y _ => ?_) hf
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    unfold detIdentity
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [vecExp_3, vec, PiLp.toLp_apply, Pi.sub_apply]
    rw [expIdentity_259, mul_comm]
  set CastGtMulMemCondition : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) := hfv.toLp stepSub with euclideanSpaceVolume
  set avImpl : Space n → EuclideanSpace ℂ (Fin n) :=
    fun y => vec fun i => -((Real.exp (w₂ y / 2) : ℂ) * conj (θ i y)) with vecExp_2
  have hav : MemLp avImpl 2 (volume.restrict Ω) := by
    refine (memLpVolume 2 mvPowerSeriesPderiv hK hKInclusion_2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      exact ((Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).mul
        (Complex.continuous_conj.comp (hθ i).1.continuous).continuousOn).neg
    · intro y hy
      have : ∀ i, θ i y = 0 := fun i => image_eq_zero_of_notMem_tsupport
        (fun h => hy (mem_iUnion.2 ⟨i, h⟩))
      ext i
      simp [vecExp_2, vec, this]
  set A : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) := hav.toLp avImpl with hAEqAdd
  set natDegreeBound : {ϑ : Space n → ℂ // ContDiffHasCompactSupportCondition Ω ϑ} × Fin n × Fin n → Space n → EuclideanSpace ℂ (Fin n) :=
    fun p y => vec fun i => (Real.exp (w₂ y / 2) : ℂ) *
      ((if i = p.2.2 then conj (fderivInProof_2 p.1.1 y (tendstoGtAtTop_3 p.2.1)) else 0) -
        (if i = p.2.1 then conj (fderivInProof_2 p.1.1 y (tendstoGtAtTop_3 p.2.2)) else 0)) with conjFderiv
  have hRangeNotMem : ∀ p, MemLp (natDegreeBound p) 2 (volume.restrict Ω) := by
    intro p
    refine (memLpVolume 2 mvPowerSeriesPderiv p.1.2.2.1 p.1.2.2.2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      have h1 := (continuousOnGtFderiv_6 isOpen_univ p.1.2.1.contDiffOn (tendstoGtAtTop_3 p.2.1)).mono (subset_univ Ω)
      have h2 := (continuousOnGtFderiv_6 isOpen_univ p.1.2.1.contDiffOn (tendstoGtAtTop_3 p.2.2)).mono (subset_univ Ω)
      refine (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).mul ?_
      split_ifs
      · exact (Complex.continuous_conj.comp_continuousOn h1).sub (Complex.continuous_conj.comp_continuousOn h2)
      · exact (Complex.continuous_conj.comp_continuousOn h1).sub continuousOn_const
      · exact continuousOn_const.sub (Complex.continuous_conj.comp_continuousOn h2)
      · exact continuousOn_const.sub continuousOn_const
    · intro y hy
      ext i
      simp [conjFderiv, vec, fderivEqZero_5 y hy]
  set D : {ϑ : Space n → ℂ // ContDiffHasCompactSupportCondition Ω ϑ} × Fin n × Fin n → Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) :=
    fun p => (hRangeNotMem p).toLp (natDegreeBound p) with denInProof_12
  set Z : Submodule ℂ (Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω)) :=
    (Submodule.span ℂ (Set.range D))ᗮ with spaceInProof_38
  have hByIdentity_302 : ∀ X, (∀ p, ⟪D p, X⟫_ℂ = 0) → X ∈ Z := by
    intro X hX
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨p, rfl⟩ := hx; exact hX p
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hExpIdentity_86 : ∀ p X, ⟪D p, X⟫_ℂ = ∫ y in Ω, (Real.exp (w₂ y / 2) : ℂ) *
      (fderivInProof_2 p.1.1 y (tendstoGtAtTop_3 p.2.1) * (X : Space n → EuclideanSpace ℂ (Fin n)) y p.2.2 -
        fderivInProof_2 p.1.1 y (tendstoGtAtTop_3 p.2.2) * (X : Space n → EuclideanSpace ℂ (Fin n)) y p.2.1) := by
    intro p X
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hRangeNotMem p).coeFn_toLp] with y hy
    simp only [denInProof_12]
    rw [hy, PiLp.inner_apply]
    simp only [conjFderiv, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, map_sub, Complex.conj_ofReal,
      apply_ite (starRingEnd ℂ), map_zero, Complex.conj_conj]
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  set bv : {ϑ : Space n → ℂ // ContDiffHasCompactSupportCondition Ω ϑ} → Space n → EuclideanSpace ℂ (Fin n) :=
    fun ϑ y => vec fun i => (Real.exp (-(w₂ y) / 2) : ℂ) * conj (endInProof_2 ϑ.1 y (tendstoGtAtTop_3 i)) with vecExp
  have hbv : ∀ ϑ, MemLp (bv ϑ) 2 (volume.restrict Ω) := by
    intro ϑ
    refine (memLpVolume 2 mvPowerSeriesPderiv ϑ.2.2.1 ϑ.2.2.2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      exact (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.neg.div_const 2))).mul
        (Complex.continuous_conj.comp_continuousOn
          ((continuousOnGtClosedBall isOpen_univ ϑ.2.1.contDiffOn _).mono (subset_univ Ω)))
    · intro y hy
      ext i
      simp [vecExp, vec, valueEqZero_425 y hy]
  set B : {ϑ : Space n → ℂ // ContDiffHasCompactSupportCondition Ω ϑ} → Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) :=
    fun ϑ => (hbv ϑ).toLp (bv ϑ) with hBdefImpl
  have hByIdentity_388 : CastGtMulMemCondition ∈ Z := by
    refine hByIdentity_302 CastGtMulMemCondition fun p => ?_
    rw [hExpIdentity_86]
    have hValuePos_4 := p.1.2
    calc _ = ∫ y in Ω, (fderivInProof_2 g y (tendstoGtAtTop_3 p.2.2) * fderivInProof_2 p.1.1 y (tendstoGtAtTop_3 p.2.1) -
          fderivInProof_2 g y (tendstoGtAtTop_3 p.2.1) * fderivInProof_2 p.1.1 y (tendstoGtAtTop_3 p.2.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [hfv.coeFn_toLp] with y hy
          simp only [euclideanSpaceVolume]
          rw [hy]
          simp only [vecExp_3, vec, PiLp.toLp_apply]
          linear_combination (fderivInProof_2 p.1.1 y (tendstoGtAtTop_3 p.2.1) * fderivInProof_2 g y (tendstoGtAtTop_3 p.2.2) -
            fderivInProof_2 p.1.1 y (tendstoGtAtTop_3 p.2.2) * fderivInProof_2 g y (tendstoGtAtTop_3 p.2.1)) * expEqOne_39 (w₂ y)
      _ = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · exact fderivEqZero_17 mvPowerSeriesPderiv hgs hValuePos_4 _ _
          · intro y hy
            rw [fderivEqZero_5 y (fun h => hy (hValuePos_4.2.2 h)), fderivEqZero_5 y (fun h => hy (hValuePos_4.2.2 h))]
            ring
  have hc : ∀ (ϑ : {ϑ : Space n → ℂ // ContDiffHasCompactSupportCondition Ω ϑ}) y v,
      conj (endInProof_2 ϑ.1 y v) = fderivInProof_2 (fun z => conj (ϑ.1 z)) y v := by
    intro ϑ y v
    have := conjIdentity_12 (θ := fun z => conj (ϑ.1 z)) (y := y)
      ((conjGt ϑ.2).1.differentiable (by simp) y) v
    simp only [Complex.conj_conj] at this
    rw [this, Complex.conj_conj]
  have hBZ : ∀ ϑ, B ϑ ∈ Z := by
    intro ϑ
    refine hByIdentity_302 (B ϑ) fun p => ?_
    rw [hExpIdentity_86]
    calc _ = ∫ y in Ω, (fderivInProof_2 (fun z => conj (ϑ.1 z)) y (tendstoGtAtTop_3 p.2.2) * fderivInProof_2 p.1.1 y (tendstoGtAtTop_3 p.2.1) -
          fderivInProof_2 (fun z => conj (ϑ.1 z)) y (tendstoGtAtTop_3 p.2.1) * fderivInProof_2 p.1.1 y (tendstoGtAtTop_3 p.2.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [(hbv ϑ).coeFn_toLp] with y hy
          simp only [hBdefImpl]
          rw [hy]
          simp only [vecExp, vec, PiLp.toLp_apply]
          rw [← hc, ← hc]
          linear_combination (fderivInProof_2 p.1.1 y (tendstoGtAtTop_3 p.2.1) * conj (endInProof_2 ϑ.1 y (tendstoGtAtTop_3 p.2.2)) -
            fderivInProof_2 p.1.1 y (tendstoGtAtTop_3 p.2.2) * conj (endInProof_2 ϑ.1 y (tendstoGtAtTop_3 p.2.1))) * expEqOne_39 (w₂ y)
      _ = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · exact fderivEqZero_17 mvPowerSeriesPderiv (conjGt ϑ.2).1.contDiffOn p.1.2 _ _
          · intro y hy
            rw [fderivEqZero_5 y (fun h => hy (p.1.2.2.2 h)), fderivEqZero_5 y (fun h => hy (p.1.2.2.2 h))]
            ring
  set A' := Z.starProjection A with starProjectionInProof_2
  have hStarProjectionApplyMemIdentity_2 : A' ∈ Z := Z.starProjection_apply_mem A
  have hSpanIdentity_2 : A - A' ∈ Zᗮ := Z.sub_starProjection_mem_orthogonal A
  have hA1 : ⟪CastGtMulMemCondition, A⟫_ℂ = ⟪CastGtMulMemCondition, A'⟫_ℂ := by
    have := Z.inner_right_of_mem_orthogonal hByIdentity_388 hSpanIdentity_2
    rwa [inner_sub_right, sub_eq_zero] at this
  have hA2 : ∀ ϑ, ⟪B ϑ, A⟫_ℂ = ⟪B ϑ, A'⟫_ℂ := fun ϑ => by
    have := Z.inner_right_of_mem_orthogonal (hBZ ϑ) hSpanIdentity_2
    rwa [inner_sub_right, sub_eq_zero] at this
  set α' : Space n → Space n :=
    fun y i => (Real.exp (w₂ y / 2) : ℂ) * (A' : Space n → EuclideanSpace ℂ (Fin n)) y i with expSpace
  set t : Space n → ℂ := fun y => (Real.exp (φ y - 2 * ψ y) : ℂ) * ∑ j, conj (fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j))
    with htdef
  have hα : AEStronglyMeasurable α' (volume.restrict Ω) := by
    have h1 : AEStronglyMeasurable (fun y => (Real.exp (w₂ y / 2) : ℂ)) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).aestronglyMeasurable measurableSetInProof_36
    have h2 : AEStronglyMeasurable (fun y => WithLp.ofLp ((A' : Space n → EuclideanSpace ℂ (Fin n)) y))
        (volume.restrict Ω) :=
      (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable A')
    exact h1.smul h2
  have eNNRealOfReal_10 : eNNRealLeMetric Ω (fun y => detIdentity (α' y)) (φ - ψ) < ⊤ := by
    refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSetInProof_36 fun y _ => ?_) (euclideanSpaceLtTop A')
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    unfold detIdentity
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [expSpace, Pi.sub_apply]
    rw [expIdentity_259, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    simp [spaceInProof_41]
  have hFinrankIdentity_4 : ∀ j, ContinuousOn (fun y => fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j)) Ω := fun j =>
    (continuousOnGtFderiv_6 isOpen_univ (hθ j).1.contDiffOn _).mono (subset_univ _)
  have hφ₁ : ContinuousOn (fun y => φ y - 2 * ψ y) Ω :=
    hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)
  have ht : AEStronglyMeasurable t (volume.restrict Ω) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSetInProof_36
    exact (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ₁)).mul
      (continuousOn_finsetSum _ fun j _ => Complex.continuous_conj.comp_continuousOn (hFinrankIdentity_4 j))
  set R : ℝ := ∫ y in Ω, ‖∑ j, fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) with hSubmoduleConditionEqMaxSubmodule
  have hCastSuccIdentity_2 : IntegrableOn (fun y => ‖∑ j, fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y)) Ω := by
    refine (memLp_one_iff_integrable.1 (memLpVolume 1 mvPowerSeriesPderiv hK hKInclusion_2 ?_ ?_)).integrableOn
    · exact ((continuous_norm.comp_continuousOn (continuousOn_finsetSum _ fun j _ => hFinrankIdentity_4 j)).pow 2).mul
        (Real.continuous_exp.comp_continuousOn hφ₁)
    · intro y hy
      have : ∀ j, fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j) = 0 := fun j =>
        fderivEqZero_5 y (fun h => hy (mem_iUnion.2 ⟨j, h⟩)) _
      simp [this]
  have normAddLe : eNNRealLeMetric Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) = ENNReal.ofReal R := by
    rw [hSubmoduleConditionEqMaxSubmodule, ofReal_integral_eq_lintegral_ofReal hCastSuccIdentity_2 (ae_of_all _ fun y => by positivity)]
    refine setLIntegral_congr_fun measurableSetInProof_36 fun y _ => ?_
    congr 1
    simp only [htdef]
    rw [← map_sum, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    simp only [Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat]
    have e : Real.exp (φ y - 2 * ψ y) ^ 2 * Real.exp (-(φ y - 2 * ψ y)) = Real.exp (φ y - 2 * ψ y) := by
      rw [sq, mul_assoc, ← Real.exp_add]
      simp
    linear_combination (‖∑ j, fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j)‖ ^ 2) * e
  have hT : ∀ ϑ, ContDiffHasCompactSupportCondition Ω ϑ → ∫ y in Ω, (∑ j, α' y j * endInProof_2 ϑ y (tendstoGtAtTop_3 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y in Ω, t y * ϑ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by
    intro ϑ hValuePos_4
    have ha : ∫ y in Ω, (∑ j, α' y j * endInProof_2 ϑ y (tendstoGtAtTop_3 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ⟪B ⟨ϑ, hValuePos_4⟩, A'⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hbv ⟨ϑ, hValuePos_4⟩).coeFn_toLp] with y hy
      simp only [hBdefImpl]
      rw [hy, PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [vecExp, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj, expSpace]
      have e1 : w₂ y / 2 + -(φ y - ψ y) = -(w₂ y) / 2 := by simp only [spaceInProof_41]; ring
      have e : (Real.exp (w₂ y / 2) : ℂ) * (Real.exp (-(φ y - ψ y)) : ℂ) = (Real.exp (-(w₂ y) / 2) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, e1]
      linear_combination ((A' : Space n → EuclideanSpace ℂ (Fin n)) y i * endInProof_2 ϑ y (tendstoGtAtTop_3 i)) * e
    have hc' : ⟪B ⟨ϑ, hValuePos_4⟩, A⟫_ℂ = ∫ y in Ω, -∑ i, conj (θ i y) * endInProof_2 ϑ y (tendstoGtAtTop_3 i) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hbv ⟨ϑ, hValuePos_4⟩).coeFn_toLp, hav.coeFn_toLp] with y hy hy'
      simp only [hBdefImpl, hAEqAdd]
      rw [hy, hy', PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [vecExp, vecExp_2, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj]
      linear_combination (-(conj (θ i y)) * endInProof_2 ϑ y (tendstoGtAtTop_3 i)) * expEqOne_27 (w₂ y)
    have hIntegrableIdentity_2 : ∀ i, Integrable (fun y => conj (θ i y) * endInProof_2 ϑ y (tendstoGtAtTop_3 i)) := fun i => by
      refine memLp_one_iff_integrable.1 (memLpVolume 1 mvPowerSeriesPderiv (hθ i).2.1 (hθ i).2.2 ?_ ?_)
      · exact ((Complex.continuous_conj.comp (hθ i).1.continuous).mul
          (continuousOn_univ.1 (continuousOnGtClosedBall isOpen_univ hValuePos_4.1.contDiffOn _))).continuousOn
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
    have hContinuousIdentity_2 : ∀ i, Integrable (fun y => conj (fderivInProof_2 (θ i) y (tendstoGtAtTop_3 i)) * ϑ y) := fun i => by
      refine memLp_one_iff_integrable.1 (memLpVolume 1 mvPowerSeriesPderiv (hθ i).2.1 (hθ i).2.2 ?_ ?_)
      · exact ((Complex.continuous_conj.comp
          (continuousOn_univ.1 (continuousOnGtFderiv_6 isOpen_univ (hθ i).1.contDiffOn _))).mul
          hValuePos_4.1.continuous).continuousOn
      · intro y hy
        simp [fderivEqZero_5 y hy]
    have hConjIdentity_2 : ∀ i, ∫ y, conj (θ i y) * endInProof_2 ϑ y (tendstoGtAtTop_3 i) = -∫ y, conj (fderivInProof_2 (θ i) y (tendstoGtAtTop_3 i)) * ϑ y :=
      fun i => by
        rw [integralIdentity_36 mvPowerSeriesPderiv ((conjGt (hθ i)).1.of_le (by simp)).contDiffOn hValuePos_4 (tendstoGtAtTop_3 i)]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [conjIdentity_12 ((hθ i).1.differentiable (by simp) y)]
    calc _ = ⟪B ⟨ϑ, hValuePos_4⟩, A'⟫_ℂ := ha
      _ = ⟪B ⟨ϑ, hValuePos_4⟩, A⟫_ℂ := (hA2 _).symm
      _ = ∫ y in Ω, -∑ i, conj (θ i y) * endInProof_2 ϑ y (tendstoGtAtTop_3 i) := hc'
      _ = ∫ y, -∑ i, conj (θ i y) * endInProof_2 ϑ y (tendstoGtAtTop_3 i) := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
          have : ∀ i, θ i y = 0 := fun i =>
            image_eq_zero_of_notMem_tsupport (fun h => hy ((hθ i).2.2 h))
          simp [this]
      _ = ∑ i, ∫ y, conj (fderivInProof_2 (θ i) y (tendstoGtAtTop_3 i)) * ϑ y := by
          rw [integral_neg, integral_finsetSum _ fun i _ => hIntegrableIdentity_2 i]
          simp only [hConjIdentity_2, Finset.sum_neg_distrib, neg_neg]
      _ = ∫ y, ∑ i, conj (fderivInProof_2 (θ i) y (tendstoGtAtTop_3 i)) * ϑ y :=
          (integral_finsetSum _ fun i _ => hContinuousIdentity_2 i).symm
      _ = ∫ y in Ω, ∑ i, conj (fderivInProof_2 (θ i) y (tendstoGtAtTop_3 i)) * ϑ y := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
          simp [image_eq_zero_of_notMem_tsupport (fun h => hy (hValuePos_4.2.2 h))]
      _ = _ := by
          refine setIntegral_congr_fun measurableSetInProof_36 fun y _ => ?_
          simp only [htdef]
          have e : (Real.exp (φ y - 2 * ψ y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]
            simp
          rw [← Finset.sum_mul]
          linear_combination (-((∑ i, conj (fderivInProof_2 (θ i) y (tendstoGtAtTop_3 i))) * ϑ y)) * e
  have hS : ∀ ϑ, ContDiffHasCompactSupportCondition Ω ϑ → ∀ j k, ∫ y in Ω, (α' y k * fderivInProof_2 ϑ y (tendstoGtAtTop_3 j) - α' y j * fderivInProof_2 ϑ y (tendstoGtAtTop_3 k)) = 0 := by
    intro ϑ hValuePos_4 j k
    have h0 : ⟪D (⟨ϑ, hValuePos_4⟩, j, k), A'⟫_ℂ = 0 :=
      (Submodule.span ℂ (Set.range D)).inner_right_of_mem_orthogonal
        (Submodule.subset_span ⟨(⟨ϑ, hValuePos_4⟩, j, k), rfl⟩) hStarProjectionApplyMemIdentity_2
    rw [hExpIdentity_86] at h0
    rw [← h0]
    congr 1
    ext y
    simp only [expSpace]
    ring
  have hL := ballLeENNReal hW mvPowerSeriesPderiv contDiffOnInProof_11 (fun y hy v => (hcomapEq y hy).2 v |>.1) hφ hψ hBallMembership_4 η b hη hIccMembership_2 fderivInProof_23 α' t
    hα ht eNNRealOfReal_10 (normAddLe ▸ ENNReal.ofReal_lt_top) hT hS
  have hIntegrableIdentity_15 : ∀ i, Integrable (fun y => fderivInProof_2 g y (tendstoGtAtTop_3 i) * θ i y) := fun i => by
    refine memLp_one_iff_integrable.1 (memLpVolume 1 mvPowerSeriesPderiv (hθ i).2.1 (hθ i).2.2 ?_ ?_)
    · exact (continuousOnGtFderiv_6 mvPowerSeriesPderiv hgs _).mul (hθ i).1.continuous.continuousOn
    · intro y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have hsnInProof : ‖∑ j, ∫ y, fderivInProof_2 g y (tendstoGtAtTop_3 j) * θ j y‖ = ‖⟪CastGtMulMemCondition, A⟫_ℂ‖ := by
    have h : ⟪CastGtMulMemCondition, A⟫_ℂ = -conj (∑ j, ∫ y, fderivInProof_2 g y (tendstoGtAtTop_3 j) * θ j y) := by
      calc ⟪CastGtMulMemCondition, A⟫_ℂ = ∫ y in Ω, -conj (∑ j, fderivInProof_2 g y (tendstoGtAtTop_3 j) * θ j y) := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hfv.coeFn_toLp, hav.coeFn_toLp] with y hy hy'
            simp only [euclideanSpaceVolume, hAEqAdd]
            rw [hy, hy', PiLp.inner_apply, map_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [vecExp_3, vecExp_2, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul,
              Complex.conj_ofReal]
            linear_combination (-(conj (fderivInProof_2 g y (tendstoGtAtTop_3 i)) * conj (θ i y))) *
              expEqOne_27 (w₂ y)
        _ = ∫ y, -conj (∑ j, fderivInProof_2 g y (tendstoGtAtTop_3 j) * θ j y) := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
            have : ∀ i, θ i y = 0 := fun i =>
              image_eq_zero_of_notMem_tsupport (fun h => hy ((hθ i).2.2 h))
            simp [this]
        _ = _ := by rw [integral_neg, integral_conj, integral_finsetSum _ fun i _ => hIntegrableIdentity_15 i]
    rw [h, norm_neg, Complex.norm_conj]
  have frameInProof_11 : ‖⟪CastGtMulMemCondition, A'⟫_ℂ‖ₑ ^ 2 ≤ eNNRealLeMetric Ω F (φ - 2 • ψ) *
      ∫⁻ y in Ω, ENNReal.ofReal (fderivInProof φ₀ y (α' y) * Real.exp (-φ y)) := by
    set a : Space n → ℝ := fun y => F y * Real.exp (-(φ y - 2 * ψ y)) with hAEqAdd_2
    set c : Space n → ℝ := fun y => fderivInProof φ₀ y (α' y) * Real.exp (-φ y) with hCEqAdd
    have hptImpl : ∀ᵐ y ∂(volume.restrict Ω), ‖⟪(CastGtMulMemCondition : Space n → EuclideanSpace ℂ (Fin n)) y,
        (A' : Space n → EuclideanSpace ℂ (Fin n)) y⟫_ℂ‖ₑ ≤
        ENNReal.ofReal (Real.sqrt (a y)) * ENNReal.ofReal (Real.sqrt (c y)) := by
      filter_upwards [hfv.coeFn_toLp, ae_restrict_mem measurableSetInProof_36] with y hy hIntermediateFieldEqBy
      simp only [euclideanSpaceVolume]
      rw [hy, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hEuclideanSpaceIdentity : ∀ i, (A' : Space n → EuclideanSpace ℂ (Fin n)) y i =
          (Real.exp (-(w₂ y) / 2) : ℂ) * α' y i := by
        intro i
        simp only [expSpace]
        rw [← mul_assoc, expEqOne_27, one_mul]
      have hinner : ⟪stepSub y, (A' : Space n → EuclideanSpace ℂ (Fin n)) y⟫_ℂ =
          (Real.exp (-(w₂ y)) : ℂ) * conj (fderivInProof_2 g y (α' y)) := by
        rw [PiLp.inner_apply, starRingEndIdentity_5, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [vecExp_3, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
          Complex.conj_conj, hEuclideanSpaceIdentity]
        have e : (Real.exp (-(w₂ y) / 2) : ℂ) * (Real.exp (-(w₂ y) / 2) : ℂ) = (Real.exp (-(w₂ y)) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          congr 2
          ring
        linear_combination (conj (fderivInProof_2 g y (tendstoGtAtTop_3 i)) * α' y i) * e
      rw [hinner, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      obtain ⟨hF0, hHcomapEq_2⟩ := hcomapEq y hIntermediateFieldEqBy
      obtain ⟨hAlgebraMapNeZero, hdb⟩ := hHcomapEq_2 (α' y)
      have h1 : ‖fderivInProof_2 g y (α' y)‖ ≤ Real.sqrt (F y * fderivInProof φ₀ y (α' y)) := Real.le_sqrt_of_sq_le hdb
      have hex : Real.exp (-(φ y - 2 * ψ y)) * Real.exp (-φ y) = Real.exp (-(w₂ y)) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [spaceInProof_41]
        ring
      have hac : a y * c y = (F y * fderivInProof φ₀ y (α' y)) * Real.exp (-(w₂ y)) ^ 2 := by
        simp only [hAEqAdd_2, hCEqAdd]
        linear_combination (F y * fderivInProof φ₀ y (α' y)) * hex
      rw [← Real.sqrt_mul (mul_nonneg hF0 (Real.exp_pos _).le), hac,
        Real.sqrt_mul (mul_nonneg hF0 hAlgebraMapNeZero), Real.sqrt_sq (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hexpImpl : ∀ u : Space n → ℝ, ContinuousOn u Ω →
        AEStronglyMeasurable (fun y => Real.exp (u y)) (volume.restrict Ω) := fun u hu =>
      (Real.continuous_exp.comp_continuousOn hu).aestronglyMeasurable measurableSetInProof_36
    have charZeroSubEqZero : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (a y))) (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable
        ((hFc.aestronglyMeasurable measurableSetInProof_36).mul (hexpImpl _ hφ₁.neg)).aemeasurable)
    have hL2 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ₀) y) Ω :=
      (contDiffOnInProof_11.fderiv_of_isOpen mvPowerSeriesPderiv (m := 1) (by simp)).continuousOn_fderiv_of_isOpen mvPowerSeriesPderiv le_rfl
    have hlm : AEStronglyMeasurable (fun y => fderivInProof φ₀ y (α' y)) (volume.restrict Ω) := by
      have pairInProof_27 := (hL2.aestronglyMeasurable measurableSetInProof_36).prodMk hα
      have hcont : Continuous (fun p : (Space n →L[ℝ] Space n →L[ℝ] ℝ) × Space n =>
          (p.1 p.2 p.2 + p.1 (I • p.2) (I • p.2)) / 4) := by fun_prop
      refine (hcont.comp_aestronglyMeasurable pairInProof_27).congr (ae_of_all _ fun y => ?_)
      simp only [fderivInProof]
    have hmcImpl : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (c y))) (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable
        (hlm.mul (hexpImpl _ hφ.continuousOn.neg)).aemeasurable)
    have hsq : ∀ x : ℝ, ENNReal.ofReal (Real.sqrt x) ^ (2 : ℝ) = ENNReal.ofReal x := by
      intro x
      rcases le_total 0 x with hx | hx
      · rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
          Real.sq_sqrt hx]
      · rw [Real.sqrt_eq_zero'.2 hx, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx,
          ENNReal.zero_rpow_of_pos (by norm_num)]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω) Real.HolderConjugate.two_two charZeroSubEqZero hmcImpl
    simp only [Pi.mul_apply, hsq] at hH
    have hOneBound_24 : ‖⟪CastGtMulMemCondition, A'⟫_ℂ‖ₑ ≤ (eNNRealLeMetric Ω F (φ - 2 • ψ)) ^ (1 / (2 : ℝ)) *
        (∫⁻ y in Ω, ENNReal.ofReal (fderivInProof φ₀ y (α' y) * Real.exp (-φ y))) ^ (1 / (2 : ℝ)) := by
      rw [L2.inner_def]
      refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae hptImpl).trans ?_)
      refine hH.trans (le_of_eq ?_)
      congr 2
      refine lintegral_congr fun y => ?_
      simp [hAEqAdd_2, nsmul_eq_mul]
    calc ‖⟪CastGtMulMemCondition, A'⟫_ℂ‖ₑ ^ 2 ≤ ((eNNRealLeMetric Ω F (φ - 2 • ψ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ y in Ω, ENNReal.ofReal (fderivInProof φ₀ y (α' y) * Real.exp (-φ y))) ^ (1 / (2 : ℝ))) ^ 2 :=
          pow_le_pow_left' hOneBound_24 2
      _ = _ := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
  have hR0Impl : 0 ≤ R := setIntegral_nonneg measurableSetInProof_36 fun y _ => by positivity
  have hfinalImpl : ENNReal.ofReal (‖⟪CastGtMulMemCondition, A'⟫_ℂ‖ ^ 2) ≤
      ENNReal.ofReal (2 * (eNNRealLeMetric Ω F (φ - 2 • ψ)).toReal * R) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine frameInProof_11.trans ?_
    calc eNNRealLeMetric Ω F (φ - 2 • ψ) * ∫⁻ y in Ω, ENNReal.ofReal (fderivInProof φ₀ y (α' y) * Real.exp (-φ y))
        ≤ eNNRealLeMetric Ω F (φ - 2 • ψ) * (2 * ENNReal.ofReal R) := by
          rw [← normAddLe]
          gcongr
      _ = ENNReal.ofReal (2 * (eNNRealLeMetric Ω F (φ - 2 • ψ)).toReal * R) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_toReal hM.ne, ENNReal.ofReal_ofNat]
          ring
  rw [hsnInProof, hA1]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfinalImpl

end Arithmetic.Hyperbolic.ContinuousOfLpLintegralMulLeLpMulTheory
