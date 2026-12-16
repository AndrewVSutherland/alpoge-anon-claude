import Mathlib
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.InfDistIsBounded
set_option autoImplicit false

noncomputable section
namespace PureShimura.InvariantKernel
open Metric Filter Topology

lemma hasDerivAtGtUpdate {e : ℕ} {f : (Fin e → ℂ) → ℂ} {z : Fin e → ℂ} (hf : DifferentiableAt ℂ f z)
    (k : Fin e) (μ : ℂ) (hμ : Function.update z k μ = z) :
    HasDerivAt (fun ν : ℂ => f (Function.update z k ν)) (fderiv ℂ f z (Pi.single k 1)) μ := by
  have h1 := hasDerivAt_update z k μ
  have hf' : HasFDerivAt f (fderiv ℂ f z) (Function.update z k μ) := by
    rw [hμ]; exact hf.hasFDerivAt
  exact hf'.comp_hasDerivAt μ h1

lemma distLeMax_3 {e : ℕ} (z w : Fin e → ℂ) (k : Fin e) (μ : ℂ) :
    dist (Function.update z k μ) w ≤ max (dist z w) (dist μ (w k)) := by
  apply (dist_pi_le_iff (le_max_of_le_left dist_nonneg)).2
  intro i
  by_cases hi : i = k
  · subst hi; simp
  · rw [Function.update_of_ne hi]; exact (dist_le_pi_dist z w i).trans (le_max_left _ _)

lemma updateMemClosedBall {e : ℕ} {w z : Fin e → ℂ} {r : ℝ} (hz : dist z w ≤ r) (k : Fin e) {μ : ℂ}
    (hμ : dist μ (z k) ≤ r) : Function.update z k μ ∈ closedBall w (2 * r) := by
  have hr : 0 ≤ r := dist_nonneg.trans hz
  rw [mem_closedBall]
  refine (distLeMax_3 z w k μ).trans (max_le (by linarith) ?_)
  calc dist μ (w k) ≤ dist μ (z k) + dist (z k) (w k) := dist_triangle _ _ _
    _ ≤ r + r := add_le_add hμ ((dist_le_pi_dist z w k).trans hz)
    _ = 2 * r := by ring

lemma fderivBound_11 {e : ℕ} {f : (Fin e → ℂ) → ℂ} {U : Set (Fin e → ℂ)} (hf : DifferentiableOn ℂ f U)
    (hU : IsOpen U) {w : Fin e → ℂ} {r M : ℝ} (hr : 0 < r) (hball : closedBall w (2 * r) ⊆ U)
    (hM : ∀ y ∈ closedBall w (2 * r), ‖f y‖ ≤ M) {z : Fin e → ℂ} (hz : z ∈ closedBall w r)
    (k : Fin e) : ‖fderiv ℂ f z (Pi.single k 1)‖ ≤ M / r := by
  rw [mem_closedBall] at hz
  have hzUImpl : z ∈ U := hball (closedBall_subset_closedBall (by linarith) (mem_closedBall.2 hz))
  rw [← (hasDerivAtGtUpdate (hf.differentiableAt (hU.mem_nhds hzUImpl)) k (z k) (Function.update_eq_self k z)).deriv]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro μ hμ
    have hmem := updateMemClosedBall hz k (mem_closedBall.1 hμ)
    exact ((hf.differentiableAt (hU.mem_nhds (hball hmem))).comp μ
      (hasDerivAt_update z k μ).differentiableAt).differentiableWithinAt
  · intro μ hμ
    exact hM _ (updateMemClosedBall hz k (le_of_eq (mem_sphere.1 hμ)))

lemma normLeMul_20 {e : ℕ} (L : (Fin e → ℂ) →L[ℂ] ℂ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ k, ‖L (Pi.single k 1)‖ ≤ B) : ‖L‖ ≤ e * B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hx : x = ∑ k, x k • (Pi.single k 1 : Fin e → ℂ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  calc ‖∑ k, L (x k • (Pi.single k 1 : Fin e → ℂ))‖
      ≤ ∑ k, ‖L (x k • (Pi.single k 1 : Fin e → ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin e, ‖x‖ * B := by
        apply Finset.sum_le_sum; intro k _
        rw [map_smul, norm_smul]
        exact mul_le_mul (norm_le_pi_norm x k) (hB k) (norm_nonneg _) (norm_nonneg _)
    _ = e * B * ‖x‖ := by simp; ring

open Complex in
lemma fderivEqUpdate {e : ℕ} {f : (Fin e → ℂ) → ℂ} {U : Set (Fin e → ℂ)} (hf : DifferentiableOn ℂ f U)
    (hU : IsOpen U) (z : Fin e → ℂ) (k : Fin e) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : ∀ μ ∈ closedBall c R, Function.update z k μ ∈ U) (hz : z k ∈ ball c R) :
    fderiv ℂ f z (Pi.single k 1) =
      (2 * Real.pi * I)⁻¹ • ∮ ζ in C(c, R), (ζ - z k) ^ (-2 : ℤ) • f (Function.update z k ζ) := by
  set g : ℂ → ℂ := fun μ => f (Function.update z k μ) with hg
  have hgd : DifferentiableOn ℂ g (closedBall c R) := by
    intro μ hμ
    exact ((hf.differentiableAt (hU.mem_nhds (hsub μ hμ))).comp μ
      (hasDerivAt_update z k μ).differentiableAt).differentiableWithinAt
  have hgcImpl : DiffContOnCl ℂ g (ball c R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hR.ne']
    exact hgd
  have hci : CircleIntegrable g c R :=
    (hgd.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR.le
  have hnot : z k ∉ sphere c |R| := by
    rw [abs_of_pos hR]
    intro h
    rw [mem_sphere] at h
    rw [mem_ball] at hz
    linarith
  have hD := (hasDerivAt_circleIntegral_sub_inv_smul hci hnot).const_smul (2 * Real.pi * I)⁻¹
  have heq : g =ᶠ[𝓝 (z k)] fun w => (2 * Real.pi * I)⁻¹ • ∮ ζ in C(c, R), (ζ - w)⁻¹ • g ζ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hgcImpl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw).symm
  have hDiscrEqOne := hD.congr_of_eventuallyEq heq
  have hzUImpl : z ∈ U := by
    have := hsub (z k) (ball_subset_closedBall hz)
    rwa [Function.update_eq_self] at this
  have h2 := hasDerivAtGtUpdate (hf.differentiableAt (hU.mem_nhds hzUImpl)) k (z k) (Function.update_eq_self k z)
  exact h2.unique hDiscrEqOne

lemma continuousLinearMapLeOne {e : ℕ} (k : Fin e) :
    ‖(ContinuousLinearMap.pi (fun i : Fin e => if i = k then (0 : (Fin e → ℂ) →L[ℂ] ℂ)
      else ContinuousLinearMap.proj i))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
  intro i
  simp only [ContinuousLinearMap.pi_apply]
  by_cases hi : i = k
  · simp [hi]
  · simp only [hi, if_false, ContinuousLinearMap.proj_apply]; exact norm_le_pi_norm x i

lemma hasFDerivAtUpdate {e : ℕ} (k : Fin e) (ζ : ℂ) (z : Fin e → ℂ) :
    HasFDerivAt (fun y : Fin e → ℂ => Function.update y k ζ)
      (ContinuousLinearMap.pi (fun i : Fin e => if i = k then (0 : (Fin e → ℂ) →L[ℂ] ℂ)
        else ContinuousLinearMap.proj i)) z := by
  apply hasFDerivAt_pi''
  intro i
  rw [ContinuousLinearMap.proj_pi]
  by_cases hi : i = k
  · subst hi
    simp only [Function.update_self, if_true]
    exact hasFDerivAt_const _ _
  · simp only [Function.update_of_ne hi, hi, if_false]
    exact hasFDerivAt_apply i z

lemma normLePow_54 {x : ℂ} {r : ℝ} (hr : 0 < r) (hx : r ≤ ‖x‖) (n : ℕ) :
    ‖x ^ (-(n : ℤ))‖ ≤ (r ^ n)⁻¹ := by
  rw [norm_zpow, zpow_neg, zpow_natCast]
  exact inv_anti₀ (pow_pos hr n) (pow_le_pow_left₀ hr.le hx n)

lemma normLeOneInProof_49 {e : ℕ} (k : Fin e) : ‖(-ContinuousLinearMap.proj k : (Fin e → ℂ) →L[ℂ] ℂ)‖ ≤ 1 := by
  rw [norm_neg]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, ContinuousLinearMap.proj_apply]
  exact norm_le_pi_norm x k

open Complex in
lemma differentiableOnGtFderiv_2 {e : ℕ} {f : (Fin e → ℂ) → ℂ} {U : Set (Fin e → ℂ)} (hf : DifferentiableOn ℂ f U)
    (hU : IsOpen U) (k : Fin e) : DifferentiableOn ℂ (fun z => fderiv ℂ f z (Pi.single k 1)) U := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set r := ε / 5 with maxInProof_116
  have hr : 0 < r := by positivity
  have hclImpl : closedBall z₀ (4 * r) ⊆ U := (closedBall_subset_ball (by linarith)).trans hεU
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ (4 * r)).exists_bound_of_continuousOn
    ((hf.mono hclImpl).continuousOn)
  have hM0Impl : 0 ≤ M := (norm_nonneg _).trans (hM z₀ (mem_closedBall_self (by positivity)))
  have hD : ∀ y ∈ closedBall z₀ (2 * r), ‖fderiv ℂ f y‖ ≤ e * (M / (2 * r)) := by
    intro y hy
    apply normLeMul_20 _ _ (by positivity)
    intro j
    exact fderivBound_11 hf hU (by positivity) (by rw [show 2 * (2 * r) = 4 * r by ring]; exact hclImpl)
      (by rw [show 2 * (2 * r) = 4 * r by ring]; exact hM) hy j
  set c := z₀ k with hc
  set R := 2 * r with hR
  have hIdealEqPosOfNeZero : 0 < R := by positivity
  have hmem : ∀ z ∈ ball z₀ r, ∀ μ ∈ closedBall c R,
      Function.update z k μ ∈ closedBall z₀ (2 * r) := by
    intro z hz μ hμ
    rw [mem_closedBall]
    refine (distLeMax_3 z z₀ k μ).trans (max_le ?_ ?_)
    · have := mem_ball.1 hz; linarith
    · exact mem_closedBall.1 hμ
  have hzkImpl : ∀ z ∈ ball z₀ r, z k ∈ ball c R := by
    intro z hz
    rw [mem_ball]
    have := (dist_le_pi_dist z z₀ k).trans_lt (mem_ball.1 hz)
    linarith
  have hsep : ∀ z ∈ ball z₀ r, ∀ θ : ℝ, r ≤ ‖circleMap c R θ - z k‖ := by
    intro z hz θ
    have h1 : dist (circleMap c R θ) c = R := by
      rw [← mem_sphere]; exact circleMap_mem_sphere c hIdealEqPosOfNeZero.le θ
    have h2 : dist (z k) c < r := (dist_le_pi_dist z z₀ k).trans_lt (mem_ball.1 hz)
    have := dist_triangle (circleMap c R θ) (z k) c
    rw [← dist_eq_norm]
    linarith
  have encardEuclideanGeometry : ∀ θ : ℝ, circleMap c R θ ∈ closedBall c R :=
    fun θ => sphere_subset_closedBall (circleMap_mem_sphere c hIdealEqPosOfNeZero.le θ)
  have hUpdateIdentity_5 : ∀ z ∈ ball z₀ r, ∀ θ : ℝ, Function.update z k (circleMap c R θ) ∈ U :=
    fun z hz θ => hclImpl (closedBall_subset_closedBall (by linarith) (hmem z hz _ (encardEuclideanGeometry θ)))
  set Φ : (Fin e → ℂ) → ℂ := fun z =>
    ∮ ζ in C(c, R), (ζ - z k) ^ (-2 : ℤ) • f (Function.update z k ζ) with hΦ
  have hformula : (fun z => fderiv ℂ f z (Pi.single k 1)) =ᶠ[𝓝 z₀]
      fun z => (2 * Real.pi * I)⁻¹ • Φ z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    exact fderivEqUpdate hf hU z k hIdealEqPosOfNeZero
      (fun μ hμ => hclImpl (closedBall_subset_closedBall (by linarith) (hmem z hz μ hμ))) (hzkImpl z hz)
  set SubmoduleParSubalgebraMatrixBindData : (Fin e → ℂ) →L[ℂ] (Fin e → ℂ) := ContinuousLinearMap.pi (fun i : Fin e =>
    if i = k then (0 : (Fin e → ℂ) →L[ℂ] ℂ) else ContinuousLinearMap.proj i) with hPowBound_81
  set F : (Fin e → ℂ) → ℝ → ℂ := fun z θ => deriv (circleMap c R) θ •
    ((circleMap c R θ - z k) ^ (-2 : ℤ) • f (Function.update z k (circleMap c R θ))) with hF
  set F' : (Fin e → ℂ) → ℝ → ((Fin e → ℂ) →L[ℂ] ℂ) := fun z θ => deriv (circleMap c R) θ •
      ((circleMap c R θ - z k) ^ (-2 : ℤ) •
          ((fderiv ℂ f (Function.update z k (circleMap c R θ))).comp SubmoduleParSubalgebraMatrixBindData) +
        f (Function.update z k (circleMap c R θ)) •
          ((((-2 : ℤ) : ℂ) * (circleMap c R θ - z k) ^ ((-2 : ℤ) - 1)) •
            (-ContinuousLinearMap.proj k))) with hF'
  have hdiff : ∀ θ : ℝ, ∀ z ∈ ball z₀ r, HasFDerivAt (fun y => F y θ) (F' z θ) z := by
    intro θ z hz
    have hNeInProof : circleMap c R θ - z k ≠ 0 := by
      intro h; have := hsep z hz θ; rw [h, norm_zero] at this; linarith
    have hap : HasFDerivAt (fun y : Fin e → ℂ => y k)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin e => ℂ) k) z :=
      hasFDerivAt_apply (𝕜 := ℂ) k z
    have hp : HasFDerivAt (fun y : Fin e → ℂ => (circleMap c R θ - y k) ^ (-2 : ℤ))
        ((((-2 : ℤ) : ℂ) * (circleMap c R θ - z k) ^ ((-2 : ℤ) - 1)) •
          (-ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin e => ℂ) k)) z :=
      by
        have h1 := hasDerivAt_zpow (-2) (circleMap c R θ - z k) (Or.inl hNeInProof)
        have h2 := hap.const_sub (circleMap c R θ)
        exact h1.comp_hasFDerivAt z h2
    have hq : HasFDerivAt (fun y : Fin e → ℂ => f (Function.update y k (circleMap c R θ)))
        ((fderiv ℂ f (Function.update z k (circleMap c R θ))).comp SubmoduleParSubalgebraMatrixBindData) z :=
      (hf.differentiableAt (hU.mem_nhds (hUpdateIdentity_5 z hz θ))).hasFDerivAt.comp z
        (hasFDerivAtUpdate k (circleMap c R θ) z)
    have := (hp.mul hq).const_smul (deriv (circleMap c R) θ)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [hF, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  have hcont : ∀ z ∈ ball z₀ r, Continuous (F z) := by
    intro z hz
    have h1 : Continuous fun θ => deriv (circleMap c R) θ := by
      simp only [deriv_circleMap]
      exact (continuous_circleMap 0 R).mul continuous_const
    have h2 : Continuous fun θ => (circleMap c R θ - z k) ^ (-2 : ℤ) := by
      have hNeInProof : ∀ θ, circleMap c R θ - z k ≠ 0 := by
        intro θ h; have := hsep z hz θ; rw [h, norm_zero] at this; linarith
      exact ((continuous_circleMap c R).sub continuous_const).zpow₀ (-2) (fun θ => Or.inl (hNeInProof θ))
    have h3 : Continuous fun θ => f (Function.update z k (circleMap c R θ)) := by
      have hc' : Continuous fun θ => Function.update z k (circleMap c R θ) :=
        continuous_const.update k (continuous_circleMap c R)
      exact (hf.continuousOn).comp_continuous hc' (fun θ => hUpdateIdentity_5 z hz θ)
    exact h1.smul (h2.smul h3)
  have hAEStronglyMeasurableEqBy_2 : Measurable (F' z₀) := by
    have hc' : Continuous fun θ => Function.update z₀ k (circleMap c R θ) :=
      continuous_const.update k (continuous_circleMap c R)
    have m1 : Measurable fun θ => fderiv ℂ f (Function.update z₀ k (circleMap c R θ)) :=
      (measurable_fderiv ℂ f).comp hc'.measurable
    have prodEqMul : Measurable fun θ => (fderiv ℂ f (Function.update z₀ k (circleMap c R θ))).comp SubmoduleParSubalgebraMatrixBindData :=
      ((ContinuousLinearMap.compL ℂ (Fin e → ℂ) (Fin e → ℂ) ℂ).flip SubmoduleParSubalgebraMatrixBindData).continuous.measurable.comp m1
    have hNeInProof : ∀ θ, circleMap c R θ - z₀ k ≠ 0 := by
      intro θ h; have := hsep z₀ (mem_ball_self hr) θ; rw [h, norm_zero] at this; linarith
    have c1 : Continuous fun θ => deriv (circleMap c R) θ := by
      simp only [deriv_circleMap]
      exact (continuous_circleMap 0 R).mul continuous_const
    have c2 : Continuous fun θ => (circleMap c R θ - z₀ k) ^ (-2 : ℤ) :=
      ((continuous_circleMap c R).sub continuous_const).zpow₀ (-2) (fun θ => Or.inl (hNeInProof θ))
    have c3Impl : Continuous fun θ => f (Function.update z₀ k (circleMap c R θ)) :=
      (hf.continuousOn).comp_continuous hc' (fun θ => hUpdateIdentity_5 z₀ (mem_ball_self hr) θ)
    have ofNatCond : Continuous fun θ => ((-2 : ℤ) : ℂ) * (circleMap c R θ - z₀ k) ^ ((-2 : ℤ) - 1) :=
      continuous_const.mul (((continuous_circleMap c R).sub continuous_const).zpow₀ _
        (fun θ => Or.inl (hNeInProof θ)))
    exact c1.measurable.smul ((c2.measurable.smul prodEqMul).add
      (c3Impl.measurable.smul (ofNatCond.measurable.smul measurable_const)))
  set bound : ℝ := R * ((r ^ 2)⁻¹ * ((e * (M / (2 * r))) * 1) + M * ((2 * (r ^ 3)⁻¹) * 1)) with hbound
  have hbdImpl : ∀ θ : ℝ, ∀ z ∈ ball z₀ r, ‖F' z θ‖ ≤ bound := by
    intro θ z hz
    have hs := hsep z hz θ
    have hnd : ‖deriv (circleMap c R) θ‖ = R := by
      rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hIdealEqPosOfNeZero]
    have hp : ‖(circleMap c R θ - z k) ^ (-2 : ℤ)‖ ≤ (r ^ 2)⁻¹ := by
      have := normLePow_54 hr hs 2
      simpa using this
    have hEquivIdentity : ‖((-2 : ℤ) : ℂ) * (circleMap c R θ - z k) ^ ((-2 : ℤ) - 1)‖ ≤ 2 * (r ^ 3)⁻¹ := by
      rw [norm_mul]
      have h3 := normLePow_54 hr hs 3
      have e3Impl : ((-2 : ℤ) - 1) = -((3 : ℕ) : ℤ) := by norm_num
      rw [e3Impl]
      have : ‖(((-2 : ℤ) : ℂ))‖ = 2 := by simp
      rw [this]
      exact mul_le_mul_of_nonneg_left h3 (by norm_num)
    have hfd := hD _ (hmem z hz _ (encardEuclideanGeometry θ))
    have hfv : ‖f (Function.update z k (circleMap c R θ))‖ ≤ M :=
      hM _ (closedBall_subset_closedBall (by linarith) (hmem z hz _ (encardEuclideanGeometry θ)))
    simp only [hF']
    rw [norm_smul, hnd]
    apply mul_le_mul_of_nonneg_left _ hIdealEqPosOfNeZero.le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      apply mul_le_mul hp _ (norm_nonneg _) (by positivity)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hfd (continuousLinearMapLeOne k) (norm_nonneg _) (by positivity))
    · rw [norm_smul, norm_smul]
      apply mul_le_mul hfv _ (by positivity) hM0Impl
      exact mul_le_mul hEquivIdentity (normLeOneInProof_49 k) (norm_nonneg _) (by positivity)
  have hNatDegreeLeG : HasFDerivAt Φ (∫ θ in (0 : ℝ)..2 * Real.pi, F' z₀ θ) z₀ := by
    have := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := MeasureTheory.volume)
      (a := 0) (b := 2 * Real.pi) (F := F) (F' := F') (x₀ := z₀) (bound := fun _ => bound)
      (isOpen_ball.mem_nhds (mem_ball_self hr))
      (by filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
          exact (hcont z hz).aestronglyMeasurable)
      ((hcont z₀ (mem_ball_self hr)).intervalIntegrable _ _)
      hAEStronglyMeasurableEqBy_2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ _ z hz => hbdImpl θ z hz)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ z hz => hdiff θ z hz)
    exact this
  have hd2Impl : DifferentiableAt ℂ (fun z => (2 * Real.pi * I)⁻¹ • Φ z) z₀ :=
    (hNatDegreeLeG.const_smul ((2 * Real.pi * I)⁻¹)).differentiableAt
  exact (hd2Impl.congr_of_eventuallyEq hformula).differentiableWithinAt

lemma fderivLePow {e : ℕ} {Ω : Set (Fin e → ℂ)} (mvPowerSeriesPderiv : IsOpen Ω) (hNeInProof : Ωᶜ.Nonempty)
    {f : (Fin e → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) {a : ℕ} {C : ℝ}
    (hC : ∀ z ∈ Ω, ‖f z‖ * infDist z Ωᶜ ^ a ≤ C) {w : Fin e → ℂ} (hw : w ∈ Ω) (k : Fin e) :
    ‖fderiv ℂ f w (Pi.single k 1)‖ * infDist w Ωᶜ ^ (a + 1) ≤ C * 3 ^ (a + 1) := by
  set d := infDist w Ωᶜ with hd
  have hDPos : 0 < d :=
    (IsClosed.notMem_iff_infDist_pos mvPowerSeriesPderiv.isClosed_compl hNeInProof).mp (fun h => h hw)
  set r := d / 3 with hr
  have hCompletionIdentityEqUnfold : 0 < r := by positivity
  have hball : closedBall w (2 * r) ⊆ Ω := by
    intro y hy
    by_contra hyc
    have h1 : dist w y < infDist w Ωᶜ := by
      rw [dist_comm]; have := mem_closedBall.1 hy; rw [← hd]; linarith
    exact notMem_of_dist_lt_infDist h1 hyc
  have hMb : ∀ y ∈ closedBall w (2 * r), ‖f y‖ ≤ C / r ^ a := by
    intro y hy
    have h1 : r ≤ infDist y Ωᶜ := by
      have := infDist_le_infDist_add_dist (x := w) (y := y) (s := Ωᶜ)
      have h2 := mem_closedBall.1 hy
      rw [dist_comm] at h2
      rw [← hd] at this
      linarith
    have h2 := hC y (hball hy)
    rw [le_div_iff₀ (pow_pos hCompletionIdentityEqUnfold a)]
    calc ‖f y‖ * r ^ a ≤ ‖f y‖ * infDist y Ωᶜ ^ a :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hCompletionIdentityEqUnfold.le h1 a) (norm_nonneg _)
      _ ≤ C := h2
  have hD := fderivBound_11 hf mvPowerSeriesPderiv hCompletionIdentityEqUnfold hball hMb (mem_closedBall_self hCompletionIdentityEqUnfold.le) k
  have hC0Impl : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg infDist_nonneg _)).trans (hC w hw)
  calc ‖fderiv ℂ f w (Pi.single k 1)‖ * d ^ (a + 1) ≤ (C / r ^ a / r) * d ^ (a + 1) :=
        mul_le_mul_of_nonneg_right hD (by positivity)
    _ = C * 3 ^ (a + 1) := by
        have hD3EqAdd : d = 3 * r := by rw [hr]; ring
        rw [hD3EqAdd, mul_pow]
        field_simp
        ring

lemma infDistBound {e : ℕ} {Ω : Set (Fin e → ℂ)} (isPreconnectedInProof_13 : Convex ℝ Ω) (hNeInProof : Ωᶜ.Nonempty)
    (hd0Impl : 0 < infDist (0 : Fin e → ℂ) Ωᶜ) {z : Fin e → ℂ} (hDistStrictBound : 0 < infDist z Ωᶜ)
    {t : ℝ} (ht0Impl : 0 ≤ t) (ht1Impl : t ≤ 1) :
    (1 - t) * infDist (0 : Fin e → ℂ) Ωᶜ + t * infDist z Ωᶜ ≤ infDist (t • z) Ωᶜ := by
  set d0 := infDist (0 : Fin e → ℂ) Ωᶜ
  set d := infDist z Ωᶜ
  rw [le_infDist hNeInProof]
  intro y hy
  by_contra hlt
  push_neg at hlt
  set ρ := (1 - t) * d0 + t * d with hρ
  have hDominantModulusEqLtOfLeOfNe : 0 < ρ := lt_of_le_of_lt dist_nonneg hlt
  set u := y - t • z with hu
  have hunImpl : ‖u‖ < ρ := by rw [hu, ← dist_eq_norm, dist_comm]; exact hlt
  have hu0 : (d0 / ρ) • u ∈ Ω := by
    by_contra hc
    refine notMem_of_dist_lt_infDist (x := (0 : Fin e → ℂ)) (s := Ωᶜ) ?_ (Set.mem_compl hc)
    rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc d0 / ρ * ‖u‖ < d0 / ρ * ρ := mul_lt_mul_of_pos_left hunImpl (by positivity)
      _ = d0 := by field_simp
  have hu1 : z + (d / ρ) • u ∈ Ω := by
    by_contra hc
    refine notMem_of_dist_lt_infDist (x := z) (s := Ωᶜ) ?_ (Set.mem_compl hc)
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    calc d / ρ * ‖u‖ < d / ρ * ρ := mul_lt_mul_of_pos_left hunImpl (by positivity)
      _ = d := by field_simp
  have hmem := isPreconnectedInProof_13 hu0 hu1 (by linarith : 0 ≤ 1 - t) ht0Impl (by ring)
  have hsum : (1 - t) * (d0 / ρ) + t * (d / ρ) = 1 := by
    rw [mul_div_assoc', mul_div_assoc', ← add_div, ← hρ, div_self hDominantModulusEqLtOfLeOfNe.ne']
  have : (1 - t) • ((d0 / ρ) • u) + t • (z + (d / ρ) • u) = y := by
    rw [smul_add, smul_smul, smul_smul, add_left_comm, ← add_smul, hsum, one_smul, hu,
      add_sub_cancel]
  rw [this] at hmem
  exact hy hmem

lemma integralLePow_2 {d : ℝ} (hd : 0 < d) {a : ℕ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..1, (d + 1 - t) ^ (-(a : ℤ) - 1) ≤ (d ^ a)⁻¹ / a := by
  have hpos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < d + 1 - t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    linarith [ht.2]
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s => (d + 1 - s) ^ (-(a : ℤ)) / a)
      ((d + 1 - t) ^ (-(a : ℤ) - 1)) t := by
    intro t ht
    have h1 := hasDerivAt_zpow (-(a : ℤ)) (d + 1 - t) (Or.inl (hpos t ht).ne')
    have h2 : HasDerivAt (fun s : ℝ => d + 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (d + 1)
    have h3 := (h1.comp t h2).div_const (a : ℝ)
    convert h3 using 1
    · funext s; rfl
    · push_cast
      field_simp
      try ring
  have hint : IntervalIntegrable (fun t : ℝ => (d + 1 - t) ^ (-(a : ℤ) - 1)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.zpow₀ (continuousOn_const.sub continuousOn_id)
    intro t ht; left; exact (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [sub_zero, add_sub_cancel_right]
  have e1 : d ^ (-(a : ℤ)) = (d ^ a)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [e1]
  have : 0 ≤ (d + 1) ^ (-(a : ℤ)) / a := by positivity
  linarith

lemma minLeAdd_7 {d0 d D t : ℝ} (hd0Impl : 0 < d0) (hd : 0 < d) (hDBound : d ≤ D) (ht0Impl : 0 ≤ t)
    (ht1Impl : t ≤ 1) : min (1 / 2) (d0 / (4 * (D + 1))) * (d + 1 - t) ≤ (1 - t) * d0 + t * d := by
  set κ := min (1 / 2) (d0 / (4 * (D + 1))) with hκ
  have hD1 : 0 < D + 1 := by linarith
  have hOneStrictBound_3 : κ ≤ 1 / 2 := min_le_left _ _
  have hCardBound_13 : κ * (4 * (D + 1)) ≤ d0 := by
    have := min_le_right (1 / 2 : ℝ) (d0 / (4 * (D + 1)))
    rw [← hκ] at this
    rwa [le_div_iff₀ (by positivity)] at this
  have hValueNonneg_22 : 0 < κ := lt_min (by norm_num) (by positivity)
  rcases le_or_gt (1 / 2) t with h | h
  · have h1 : κ * d ≤ t * d := by nlinarith
    have h2 : κ ≤ d0 := by nlinarith
    have h3 : κ * (1 - t) ≤ (1 - t) * d0 := by nlinarith
    nlinarith
  · have h1 : κ * (d + 1 - t) ≤ κ * (D + 1) := by nlinarith
    have h2 : κ * (D + 1) ≤ d0 / 4 := by nlinarith
    have h3 : d0 / 2 ≤ (1 - t) * d0 := by nlinarith
    nlinarith

lemma singleIdentity_172 {e : ℕ} (L : (Fin e → ℂ) →L[ℂ] ℂ) (z : Fin e → ℂ) :
    L z = ∑ j, z j * L (Pi.single j 1) := by
  have hz : z = ∑ j, z j • (Pi.single j 1 : Fin e → ℂ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz]
  simp [map_sum, map_smul]

lemma fderivIdentity_63 {e : ℕ} {Ω : Set (Fin e → ℂ)} (mvPowerSeriesPderiv : IsOpen Ω) (isPreconnectedInProof_13 : Convex ℝ Ω) (h0 : 0 ∈ Ω)
    {f : (Fin e → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hcont : ∀ j, ContinuousOn (fun z => fderiv ℂ f z (Pi.single j 1)) Ω) {z : Fin e → ℂ}
    (hz : z ∈ Ω) :
    f z = f 0 + ∑ j, z j * ∫ t in (0 : ℝ)..1, fderiv ℂ f ((t : ℂ) • z) (Pi.single j 1) := by
  have hmem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t : ℂ) • z ∈ Ω := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [Complex.coe_smul]
    exact isPreconnectedInProof_13.smul_mem_of_zero_mem h0 hz ht
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f ((s : ℂ) • z))
      (fderiv ℂ f ((t : ℂ) • z) z) t := by
    intro t ht
    have hinImpl : HasDerivAt (fun s : ℝ => (s : ℂ) • z) z t := by
      have := ((hasDerivAt_id t).ofReal_comp).smul_const z
      simpa using this
    have hout := ((hf.differentiableAt (mvPowerSeriesPderiv.mem_nhds (hmem t ht))).hasFDerivAt.restrictScalars ℝ)
    exact hout.comp_hasDerivAt t hinImpl
  have hcj : ∀ j, ContinuousOn (fun t : ℝ => fderiv ℂ f ((t : ℂ) • z) (Pi.single j 1)) (Set.uIcc 0 1) := by
    intro j
    apply (hcont j).comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) • z).continuousOn
    intro t ht; exact hmem t ht
  have hint : IntervalIntegrable (fun t : ℝ => fderiv ℂ f ((t : ℂ) • z) z) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    have : (fun t : ℝ => fderiv ℂ f ((t : ℂ) • z) z) =
        fun t : ℝ => ∑ j, z j * fderiv ℂ f ((t : ℂ) • z) (Pi.single j 1) := by
      ext t; exact singleIdentity_172 _ z
    rw [this]
    exact continuousOn_finset_sum _ fun j _ => continuousOn_const.mul (hcj j)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul] at hftc
  have hsplit : ∫ t in (0 : ℝ)..1, fderiv ℂ f ((t : ℂ) • z) z =
      ∑ j, z j * ∫ t in (0 : ℝ)..1, fderiv ℂ f ((t : ℂ) • z) (Pi.single j 1) := by
    have : (fun t : ℝ => fderiv ℂ f ((t : ℂ) • z) z) =
        fun t : ℝ => ∑ j, z j * fderiv ℂ f ((t : ℂ) • z) (Pi.single j 1) := by
      ext t; exact singleIdentity_172 _ z
    rw [this, intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl; intro j _
      rw [intervalIntegral.integral_const_mul]
    · intro j _
      exact (continuousOn_const.mul (hcj j)).intervalIntegrable
  rw [← hsplit, hftc]
  ring

lemma differentiableOnGtIntegral {e : ℕ} {Ω : Set (Fin e → ℂ)} (mvPowerSeriesPderiv : IsOpen Ω) (isPreconnectedInProof_13 : Convex ℝ Ω) (h0 : 0 ∈ Ω)
    {g : (Fin e → ℂ) → ℂ} (hg : DifferentiableOn ℂ g Ω) :
    DifferentiableOn ℂ (fun z => ∫ t in (0 : ℝ)..1, g ((t : ℂ) • z)) Ω := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hMetricIsOpenIff_4⟩ := Metric.isOpen_iff.mp mvPowerSeriesPderiv z₀ hz₀
  set ρ := ε / 2 with hρ
  have hDominantModulusEqLtOfLeOfNe : 0 < ρ := by positivity
  have hClosedBallEqClosedBallSubsetBall_2 : closedBall z₀ ρ ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hMetricIsOpenIff_4
  have hsmImpl : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ∀ x ∈ Ω, (t : ℂ) • x ∈ Ω := by
    intro t ht x hx
    rw [Complex.coe_smul]
    exact isPreconnectedInProof_13.smul_mem_of_zero_mem h0 hx ht
  set K := (fun p : ℝ × (Fin e → ℂ) => (p.1 : ℂ) • p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ closedBall z₀ ρ) with hLogIdentity_4
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall z₀ ρ)).image (by fun_prop)
  have hKInclusion_2 : K ⊆ Ω := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact hsmImpl t ht x (hClosedBallEqClosedBallSubsetBall_2 hx)
  obtain ⟨δ, hδ, hTrdegEqBy⟩ := hK.exists_cthickening_subset_open mvPowerSeriesPderiv hKInclusion_2
  obtain ⟨M₂, hM₂⟩ := (hK.cthickening (r := δ)).exists_bound_of_continuousOn
    (hg.continuousOn.mono hTrdegEqBy)
  have hCastSuccIdentity : ∀ p ∈ K, ‖fderiv ℂ g p‖ ≤ e * (M₂ / (δ / 2)) := by
    intro p hp
    have hM0Impl : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ p (Metric.self_subset_cthickening K hp))
    apply normLeMul_20 _ _ (by positivity)
    intro k
    have hsub : closedBall p (2 * (δ / 2)) ⊆ cthickening δ K := by
      rw [show 2 * (δ / 2) = δ by ring]; exact Metric.closedBall_subset_cthickening hp δ
    exact fderivBound_11 hg mvPowerSeriesPderiv (by positivity) (hsub.trans hTrdegEqBy) (fun y hy => hM₂ y (hsub hy))
      (mem_closedBall_self (by positivity)) k
  set F : (Fin e → ℂ) → ℝ → ℂ := fun x t => g ((t : ℂ) • x) with hF
  set F' : (Fin e → ℂ) → ℝ → ((Fin e → ℂ) →L[ℂ] ℂ) := fun x t => (t : ℂ) • fderiv ℂ g ((t : ℂ) • x)
    with hF'
  have hUIocEqIoc : Set.uIoc (0 : ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le zero_le_one
  have hInertiaEqBot_2 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ ball z₀ ρ, (t : ℂ) • x ∈ K := by
    intro t ht x hx
    exact ⟨⟨t, x⟩, ⟨Set.Ioc_subset_Icc_self ht, ball_subset_closedBall hx⟩, rfl⟩
  have hdiff : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ ball z₀ ρ, HasFDerivAt (fun y => F y t) (F' x t) x := by
    intro t ht x hx
    have hpx := hKInclusion_2 (hInertiaEqBot_2 t ht x hx)
    have h1 := (hg.differentiableAt (mvPowerSeriesPderiv.mem_nhds hpx)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (t : ℂ))
    refine h1.congr_fderiv ?_
    ext v
    simp [hF']
  have hContinuousOnEqBy_4 : ∀ x ∈ ball z₀ ρ, ContinuousOn (F x) (Set.Icc 0 1) := by
    intro x hx
    apply hg.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) • x).continuousOn
    intro t ht
    exact hsmImpl t ht x (hClosedBallEqClosedBallSubsetBall_2 (ball_subset_closedBall hx))
  have hMeasurableEqBy_5 : Measurable (F' z₀) := by
    have m1 : Measurable fun t : ℝ => fderiv ℂ g ((t : ℂ) • z₀) :=
      (measurable_fderiv ℂ g).comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) • z₀).measurable
    exact (Complex.continuous_ofReal.measurable).smul m1
  have hΦ := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 1) (F := F) (F' := F') (x₀ := z₀)
    (bound := fun _ => e * (M₂ / (δ / 2)))
    (isOpen_ball.mem_nhds (mem_ball_self hDominantModulusEqLtOfLeOfNe))
    (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hDominantModulusEqLtOfLeOfNe)] with x hx
      rw [hUIocEqIoc]
      exact ((hContinuousOnEqBy_4 x hx).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact hContinuousOnEqBy_4 z₀ (mem_ball_self hDominantModulusEqLtOfLeOfNe))
    hMeasurableEqBy_5.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht x hx => by
      rw [hUIocEqIoc] at ht
      simp only [hF']
      rw [norm_smul]
      have ht1Impl : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
      calc ‖(t : ℂ)‖ * ‖fderiv ℂ g ((t : ℂ) • x)‖ ≤ 1 * (e * (M₂ / (δ / 2))) :=
            mul_le_mul ht1Impl (hCastSuccIdentity _ (hInertiaEqBot_2 t ht x hx)) (norm_nonneg _) zero_le_one
        _ = e * (M₂ / (δ / 2)) := one_mul _)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht x hx => by
      rw [hUIocEqIoc] at ht
      exact hdiff t ht x hx)
  exact hΦ.differentiableAt.differentiableWithinAt

theorem subsingletonElimInProof_4 : IsOpenConvexCondition_3 := by
  intro e Ω a f mvPowerSeriesPderiv isPreconnectedInProof_13 hCorollariesEqBy h0 ha hOneLeMul_4
  obtain ⟨hfd, C, hC⟩ := hOneLeMul_4
  classical
  by_cases he : e = 0
  · subst he
    refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun z _ => ?_⟩
    have : z = 0 := Subsingleton.elim _ _
    subst this
    simp
  have hNeInProof : Ωᶜ.Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hcon
    haveI : Nonempty (Fin e) := ⟨⟨0, Nat.pos_of_ne_zero he⟩⟩
    rw [hcon] at hCorollariesEqBy
    exact NormedSpace.unbounded_univ ℂ (Fin e → ℂ) hCorollariesEqBy
  have hclImpl : IsClosed Ωᶜ := mvPowerSeriesPderiv.isClosed_compl
  have hpos : ∀ z ∈ Ω, 0 < infDist z Ωᶜ := fun z hz =>
    (IsClosed.notMem_iff_infDist_pos hclImpl hNeInProof).mp (fun h => h hz)
  have hInfDist : 0 < infDist (0 : Fin e → ℂ) Ωᶜ := hpos 0 h0
  obtain ⟨y₀, hy₀⟩ := hNeInProof
  obtain ⟨hFinrankSupLeIdentity, hAevalAeval⟩ := hCorollariesEqBy.subset_closedBall 0
  have hDBound : ∀ z ∈ Ω, infDist z Ωᶜ ≤ hFinrankSupLeIdentity + ‖y₀‖ := by
    intro z hz
    calc infDist z Ωᶜ ≤ dist z y₀ := infDist_le_dist_of_mem hy₀
      _ ≤ ‖z‖ + ‖y₀‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ hFinrankSupLeIdentity + ‖y₀‖ := by have := mem_closedBall_zero_iff.mp (hAevalAeval hz); linarith
  have hreg : ∀ j, DifferentiableOn ℂ (fun z => fderiv ℂ f z (Pi.single j 1)) Ω :=
    fun j => differentiableOnGtFderiv_2 hfd mvPowerSeriesPderiv j
  refine ⟨fun j z => ∫ t in (0 : ℝ)..1, fderiv ℂ f ((t : ℂ) • z) (Pi.single j 1),
    fun j => ⟨differentiableOnGtIntegral mvPowerSeriesPderiv isPreconnectedInProof_13 h0 (hreg j), ?_⟩,
    fun z hz => fderivIdentity_63 mvPowerSeriesPderiv isPreconnectedInProof_13 h0 hfd (fun j => (hreg j).continuousOn) hz⟩
  set d0 := infDist (0 : Fin e → ℂ) Ωᶜ with hd0Impl
  set D0Impl := hFinrankSupLeIdentity + ‖y₀‖ with hD0
  set κ := min (1 / 2) (d0 / (4 * (D0Impl + 1))) with hκ
  have hTransLeIdentity_9 : 0 < D0Impl := hInfDist.trans_le (hDBound 0 h0)
  have hValueNonneg_22 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hC0Impl : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg infDist_nonneg _)).trans (hC 0 h0)
  set K₃ := C * 3 ^ (a + 1) * (κ ^ (a + 1))⁻¹ with hK₃
  have hAbsNonnegIdentity_6 : 0 ≤ K₃ := by positivity
  refine ⟨K₃ / a, fun z hz => ?_⟩
  show ‖∫ t in (0 : ℝ)..1, fderiv ℂ f ((t : ℂ) • z) (Pi.single j 1)‖ * infDist z Ωᶜ ^ a ≤ K₃ / a
  set d := infDist z Ωᶜ with hd
  have hDPos : 0 < d := hpos z hz
  have hptImpl : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℂ f ((t : ℂ) • z) (Pi.single j 1)‖ ≤ K₃ * (d + 1 - t) ^ (-(a : ℤ) - 1) := by
    intro t ht
    have hw : (t : ℂ) • z ∈ Ω := by
      rw [Complex.coe_smul]; exact isPreconnectedInProof_13.smul_mem_of_zero_mem h0 hz ht
    have hg := fderivLePow mvPowerSeriesPderiv ⟨y₀, hy₀⟩ hfd hC hw j
    have hDenIdentity_3 := infDistBound isPreconnectedInProof_13 ⟨y₀, hy₀⟩ hInfDist hDPos ht.1 ht.2
    rw [← Complex.coe_smul] at hDenIdentity_3
    have hk := minLeAdd_7 hInfDist hDPos (hDBound z hz) ht.1 ht.2
    have hX : 0 < κ * (d + 1 - t) := mul_pos hValueNonneg_22 (by linarith [ht.2])
    have hXI : κ * (d + 1 - t) ≤ infDist ((t : ℂ) • z) Ωᶜ := hk.trans hDenIdentity_3
    have hI : 0 < infDist ((t : ℂ) • z) Ωᶜ := hX.trans_le hXI
    have h1 : ‖fderiv ℂ f ((t : ℂ) • z) (Pi.single j 1)‖ ≤
        C * 3 ^ (a + 1) / infDist ((t : ℂ) • z) Ωᶜ ^ (a + 1) := by
      rw [le_div_iff₀ (pow_pos hI _)]; exact hg
    have h2 : C * 3 ^ (a + 1) / infDist ((t : ℂ) • z) Ωᶜ ^ (a + 1) ≤
        C * 3 ^ (a + 1) / (κ * (d + 1 - t)) ^ (a + 1) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hX _) (pow_le_pow_left₀ hX.le hXI _)
    have e1 : (d + 1 - t) ^ (-(a : ℤ) - 1) = ((d + 1 - t) ^ (a + 1))⁻¹ := by
      rw [show -(a : ℤ) - 1 = -((a + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    have h3 : C * 3 ^ (a + 1) / (κ * (d + 1 - t)) ^ (a + 1) = K₃ * (d + 1 - t) ^ (-(a : ℤ) - 1) := by
      rw [e1, hK₃, mul_pow]
      have : 0 < d + 1 - t := by linarith [ht.2]
      field_simp
    linarith
  have hcont : ContinuousOn (fun t : ℝ => K₃ * (d + 1 - t) ^ (-(a : ℤ) - 1)) (Set.uIcc 0 1) := by
    apply continuousOn_const.mul
    apply ContinuousOn.zpow₀ (continuousOn_const.sub continuousOn_id)
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    left; have := ht.2; exact (by linarith : (0 : ℝ) < d + 1 - t).ne'
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) zero_le_one
    (f := fun t : ℝ => fderiv ℂ f ((t : ℂ) • z) (Pi.single j 1))
    (Filter.Eventually.of_forall fun t ht => hptImpl t (Set.Ioc_subset_Icc_self ht))
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hnorm
  have hib := integralLePow_2 hDPos ha
  have hda : 0 < d ^ a := pow_pos hDPos a
  calc ‖∫ t in (0 : ℝ)..1, fderiv ℂ f ((t : ℂ) • z) (Pi.single j 1)‖ * d ^ a
      ≤ (K₃ * ((d ^ a)⁻¹ / a)) * d ^ a :=
        mul_le_mul_of_nonneg_right (hnorm.trans (mul_le_mul_of_nonneg_left hib hAbsNonnegIdentity_6)) hda.le
    _ = K₃ / a := by field_simp

end PureShimura.InvariantKernel
