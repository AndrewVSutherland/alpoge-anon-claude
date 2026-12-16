import P.ArithmeticHyperbolicity.HyperbolicCones.Regular

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.FderivOfIsOpenContinuousOnFderivOfTheory

variable {N : ℕ}

private lemma unfoldFderivEq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (h : f =ᶠ[𝓝 y] g) (v : E) : fderivInProof f y v = fderivInProof g y v := by
  unfold fderivInProof
  rw [h.fderiv.fderiv_eq]

private lemma contDiffAtInProof_4 {ψ : Space N → ℝ} (hψ : ContDiffOnCondition ψ) {y : Space N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 ψ y :=
  (hψ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)

private lemma spaceContinuousLinearMapEq (hL : SpaceContDiffAtCondition) {ψ : Space N → ℝ} (hψ : ContDiffOnCondition ψ) {y : Space N} (hy : y ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (V : Space N) : fderivInProof ψ (c • y) (c • V) = fderivInProof ψ y V := by
  set L : Space N →L[ℂ] Space N := c • ContinuousLinearMap.id ℂ (Space N) with hLdef
  have hLz : ∀ z, L z = c • z := fun z => by simp [hLdef]
  have hcomp : ψ ∘ L = ψ := funext fun z => by simp [hLz, hψ.2 c z hc]
  have key := hL.2.1 (Space N) (Space N) ψ L y V (by rw [hLz]; exact contDiffAtInProof_4 hψ (smul_ne_zero hc hy))
    (L.analyticAt y)
  rw [hcomp, L.fderiv, hLz, hLz] at key
  exact key.symm

private lemma addIdentity_777 (hL : SpaceContDiffAtCondition) {ψ : Space N → ℝ} (hψ : ContDiffOnCondition ψ) {y : Space N}
    (hy : y ≠ 0) (a : ℂ) (V : Space N) : fderivInProof ψ y (a • y + V) = fderivInProof ψ y V := by
  set Φ : ℂ × ℂ → Space N := fun q => (1 + q.1) • y + ((1 + q.1) * q.2) • V with hΦ
  set P : ℂ × ℂ → Space N := fun q => y + q.2 • V with hP
  have hNatDegreeLeG : HasFDerivAt Φ ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight y +
      ((1 + (0 : ℂ × ℂ).1) • ContinuousLinearMap.snd ℂ ℂ ℂ +
        (0 : ℂ × ℂ).2 • ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight V) (0 : ℂ × ℂ) := by
    have h1 : HasFDerivAt (fun q : ℂ × ℂ => 1 + q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (0 : ℂ × ℂ) :=
      (hasFDerivAt_fst).const_add 1
    exact (h1.smul_const y).add ((h1.mul hasFDerivAt_snd).smul_const V)
  have hNatDegreeLeN : HasFDerivAt P ((ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight V) (0 : ℂ × ℂ) :=
    (hasFDerivAt_snd.smul_const V).const_add y
  have hu : AnalyticAt ℂ (fun q : ℂ × ℂ => 1 + q.1) 0 := analyticAt_const.add analyticAt_fst
  have hAlgebraMapIdentity_23 : AnalyticAt ℂ Φ 0 :=
    (hu.smul analyticAt_const).add ((hu.mul analyticAt_snd).smul analyticAt_const)
  have hPa : AnalyticAt ℂ P 0 := analyticAt_const.add (analyticAt_snd.smul analyticAt_const)
  have mvPowerSeriesConstantCoeff_4 : Φ 0 = y := by simp [hΦ]
  have hP0 : P 0 = y := by simp [hP]
  have e1 := hL.2.1 (ℂ × ℂ) (Space N) ψ Φ 0 (a, 1) (by rw [mvPowerSeriesConstantCoeff_4]; exact contDiffAtInProof_4 hψ hy) hAlgebraMapIdentity_23
  have e2 := hL.2.1 (ℂ × ℂ) (Space N) ψ P 0 (a, 1) (by rw [hP0]; exact contDiffAtInProof_4 hψ hy) hPa
  rw [hNatDegreeLeG.fderiv, mvPowerSeriesConstantCoeff_4] at e1
  rw [hNatDegreeLeN.fderiv, hP0] at e2
  have logHeightLeFinrank : ψ ∘ Φ =ᶠ[𝓝 0] ψ ∘ P := by
    have hNeInProof : ∀ᶠ q : ℂ × ℂ in 𝓝 0, 1 + q.1 ≠ 0 :=
      (continuous_const.add continuous_fst).continuousAt.eventually_ne (by simp)
    filter_upwards [hNeInProof] with q hq
    have : Φ q = (1 + q.1) • P q := by
      simp only [hΦ, hP, smul_add, mul_smul]
    simp only [Function.comp, this, hψ.2 _ _ hq]
  have e3Impl := unfoldFderivEq logHeightLeFinrank (a, 1)
  simp at e1 e2
  rw [← e1, ← e2, e3Impl]

private lemma normLeDetIdentity (V : Space N) : ‖V‖ ^ 2 ≤ detIdentity V := by
  have h0 : 0 ≤ detIdentity V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ‖V‖ ≤ Real.sqrt (detIdentity V) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖V j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖V‖ ^ 2 ≤ Real.sqrt (detIdentity V) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = detIdentity V := Real.sq_sqrt h0

private lemma normIdentity_3 (c : ℂ) (y : Space N) : detIdentity (c • y) = ‖c‖ ^ 2 * detIdentity y := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma starEqDetIdentity (y : Space N) : star y ⬝ᵥ y = (detIdentity y : ℂ) := by
  simp only [dotProduct, detIdentity, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Complex.conj_mul' (y i)

private lemma arithmeticPos_2 {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have : 0 < ‖y i‖ ^ 2 := by positivity
  exact lt_of_lt_of_le this
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem mulBoundInProof_119 (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) {N : ℕ} (ψ : Space N → ℝ)
    (hψ : ContDiffOnCondition ψ) : ∃ K : ℝ, ∀ y : Space N, y ≠ 0 → ∀ V, |fderivInProof ψ y V| ≤ K * measurableEqCons y V := by
  set S : Set (Space N) := {y | detIdentity y = 1} with hSdef
  have hContDiffEqContDiffId : Continuous (fun y : Space N => detIdentity y) := by
    unfold detIdentity; fun_prop
  have hS : IsCompact S := by
    refine isCompact_of_isClosed_isBounded (isClosed_eq hContDiffEqContDiffId continuous_const) ?_
    refine (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : Space N) 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖y‖ ^ 2 ≤ 1 := (normLeDetIdentity y).trans (le_of_eq hy)
    nlinarith [norm_nonneg y]
  have hS0 : S ⊆ {0}ᶜ := fun y hy h0 => by
    simp only [mem_singleton_iff] at h0
    simp [hSdef, h0, detIdentity] at hy
  have hcont : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ ψ) y) {0}ᶜ :=
    (hψ.1.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by simp)).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton (by simp)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (hcont.mono hS0)
  have hSphereMembership_2 : ∀ y ∈ S, ∀ W : Space N, |fderivInProof ψ y W| ≤ M / 2 * detIdentity W := by
    intro y hy W
    set D := fderiv ℝ (fderiv ℝ ψ) y
    have hIWImpl : ‖(I • W : Space N)‖ = ‖W‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    have h1 : |D W W| ≤ ‖D‖ * ‖W‖ * ‖W‖ := by
      rw [← Real.norm_eq_abs]; exact D.le_opNorm₂ W W
    have h2 : |D (I • W) (I • W)| ≤ ‖D‖ * ‖W‖ * ‖W‖ := by
      rw [← Real.norm_eq_abs, ← hIWImpl]; exact D.le_opNorm₂ _ _
    have hD : ‖D‖ ≤ M := hM y hy
    have hW := normLeDetIdentity W
    have hBallMembership_4 : fderivInProof ψ y W = (D W W + D (I • W) (I • W)) / 4 := rfl
    rw [hBallMembership_4, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h3 : |D W W + D (I • W) (I • W)| ≤ 2 * (‖D‖ * ‖W‖ ^ 2) := by
      calc _ ≤ |D W W| + |D (I • W) (I • W)| := abs_add_le _ _
        _ ≤ _ := by nlinarith
    have h4 : ‖D‖ * ‖W‖ ^ 2 ≤ M * detIdentity W := by
      have : 0 ≤ ‖D‖ := norm_nonneg _
      calc ‖D‖ * ‖W‖ ^ 2 ≤ ‖D‖ * detIdentity W := mul_le_mul_of_nonneg_left hW this
        _ ≤ M * detIdentity W := mul_le_mul_of_nonneg_right hD ((sq_nonneg _).trans hW)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hSpaceEqBy_2 : ∀ y ∈ S, ∀ V : Space N, |fderivInProof ψ y V| ≤ M / 2 * measurableEqCons y V := by
    intro y hy V
    have hy0 : y ≠ 0 := fun h => hS0 hy (by simp [h])
    set a := star y ⬝ᵥ V
    set W := V - a • y with hW
    have hVW : V = a • y + W := by rw [hW]; abel
    have hSpanIdentity_2 : star y ⬝ᵥ W = 0 := by
      rw [hW, dotProduct_sub, dotProduct_smul, starEqDetIdentity, show detIdentity y = 1 from hy]
      simp [a]
    have hBallMembership_7 : measurableEqCons y V = detIdentity W := by
      have := (hG N 0).2 y hy0
      have e := (this.2 W).2.2.2 1 a one_ne_zero
      rw [one_smul, one_smul, add_comm] at e
      rw [hVW, e]
      simp only [measurableEqCons, hSpanIdentity_2, norm_zero, show detIdentity y = 1 from hy]
      ring
    rw [hBallMembership_7, hVW, addIdentity_777 hL hψ hy0]
    exact hSphereMembership_2 y hy W
  refine ⟨M / 2, fun y hy V => ?_⟩
  have hp := arithmeticPos_2 hy
  set r := Real.sqrt (detIdentity y)
  have hr : 0 < r := Real.sqrt_pos.2 hp
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, hr.ne']
  have hcyImpl : c • y ∈ S := by
    show detIdentity (c • y) = 1
    rw [normIdentity_3]
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_pow,
      Real.sq_sqrt hp.le, r]
    exact inv_mul_cancel₀ hp.ne'
  have e1 := spaceContinuousLinearMapEq hL hψ hy hc V
  have e2 := (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc
  rw [zero_smul, add_zero] at e2
  rw [← e1, ← e2]
  exact hSpaceEqBy_2 _ hcyImpl _

end Arithmetic.Hyperbolic.FderivOfIsOpenContinuousOnFderivOfTheory
