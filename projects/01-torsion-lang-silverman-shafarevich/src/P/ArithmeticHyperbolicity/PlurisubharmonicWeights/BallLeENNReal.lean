import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.SpaceNeZero
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.HdiscUpperSemicontinuousWithinAt

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.FderivAddConstContDiffIdTheory

open Arithmetic.Hyperbolic

private lemma spaceContinuousLinearMapEq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) (t : ℝ) :
    fderivInProof f y (t • v) = t ^ 2 * fderivInProof f y v := by
  unfold fderivInProof
  have h1 : (I • (t • v)) = t • (I • v) := smul_comm I t v
  rw [h1]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma fderivIdentity_101 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (α β γ : ℝ) (v : E) :
    fderivInProof (fun x => α * f x + β * g x + γ) y v = α * fderivInProof f y v + β * fderivInProof g y v := by
  have hfe : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hgeImpl : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ g x :=
    (hg.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun x => α * f x + β * g x + γ) =ᶠ[𝓝 y]
      fun x => α • fderiv ℝ f x + β • fderiv ℝ g x := by
    filter_upwards [hfe, hgeImpl] with x hx1 hx2
    rw [fderiv_add_const]
    exact ((hx1.hasFDerivAt.const_mul α).add (hx2.hasFDerivAt.const_mul β)).fderiv
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold fderivInProof
  have h2 : HasFDerivAt (fun x => α • fderiv ℝ f x + β • fderiv ℝ g x)
      (α • fderiv ℝ (fderiv ℝ f) y + β • fderiv ℝ (fderiv ℝ g) y) y :=
    (hf1.hasFDerivAt.const_smul α).add (hg1.hasFDerivAt.const_smul β)
  rw [heq.fderiv_eq, h2.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma detIdentityLePow {n : ℕ} (y : Space n) (t R : ℝ) (hy : ‖y‖ ≤ R) :
    detIdentity (t • y) ≤ t ^ 2 * (n * R ^ 2) := by
  unfold detIdentity
  have h : ∀ i, ‖(t • y) i‖ ^ 2 ≤ t ^ 2 * R ^ 2 := by
    intro i
    rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm y i).trans hy) 2) (sq_nonneg t)
  calc ∑ i, ‖(t • y) i‖ ^ 2 ≤ ∑ _i : Fin n, t ^ 2 * R ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = t ^ 2 * (n * R ^ 2) := by simp; ring

private lemma contDiffGt {n : ℕ} : ContDiff ℝ 2 (detIdentity : Space n → ℝ) := by
  unfold detIdentity
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem ballLeENNReal_2 (hL : SpaceContDiffAtCondition) (hP : SpaceIsOpenCondition_4) {n : ℕ} {κ : ℝ} {C : NNReal}
    (hE : ∀ k : Space n → ℝ, ExpConditionClosedBallCondition (ball 0 4) k → (∀ y ∈ ball 0 4, k y ≤ 0) → -κ ≤ k 0 →
      eNNRealLeMetric (ball 0 1) 1 k ≤ C)
    {W S : Space n → ℝ} {a : Space n} {s L : ℝ} (hs : 0 < s) (hL0Impl : 0 ≤ L)
    (hW : ExpConditionClosedBallCondition (ball a (8 * s)) W)
    (hS : ∀ z ∈ ball a (8 * s), ContDiffAt ℝ ∞ S z ∧ ∀ u, fderivInProof S z u ≤ L * detIdentity u)
    (hBallMembership_2 : ∀ z ∈ ball a (8 * s), W z ≤ S z) (ha : S a - W a + 64 * n * L * s ^ 2 ≤ κ) :
    ∫⁻ z in ball a (2 * s), ENNReal.ofReal (Real.exp (S z - W z)) ≤
      ENNReal.ofReal ((2 * s) ^ (2 * n)) * C := by
  set t : ℝ := 2 * s with adicAbvAddLeMax_2
  have ht : 0 < t := by positivity
  set c : ℝ := 64 * n * L * s ^ 2 with submoduleInProof_696
  set existsDifferentiableOnMetric : Space n → Space n := fun ζ => a + t • ζ with spaceInProof_45
  have hContinuousEqContinuousConst_2 : Continuous existsDifferentiableOnMetric := continuous_const.add (continuous_const_smul t)
  have hBallEqBy_4 : ∀ ζ ∈ ball (0 : Space n) 4, existsDifferentiableOnMetric ζ ∈ ball a (8 * s) := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm] at hζ ⊢
    rw [sub_zero] at hζ
    simp only [existsDifferentiableOnMetric, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  have hAddIdentity_158 : existsDifferentiableOnMetric = fun ζ => a + (t : ℂ) • ζ := by
    funext ζ; simp [existsDifferentiableOnMetric, Complex.coe_smul]
  have hHasFDerivAtEqBy : ∀ ζ, HasFDerivAt (𝕜 := ℂ) existsDifferentiableOnMetric ((t : ℂ) • ContinuousLinearMap.id ℂ (Space n)) ζ := by
    intro ζ
    rw [hAddIdentity_158]
    exact ((hasFDerivAt_id ζ).const_smul (t : ℂ)).const_add a
  have hAnalyticAtEqBy_5 : ∀ ζ, AnalyticAt ℂ existsDifferentiableOnMetric ζ := by
    intro ζ
    rw [hAddIdentity_158]
    exact analyticAt_const.add
      (((t : ℂ) • ContinuousLinearMap.id ℂ (Space n)).analyticAt ζ)
  have hFderivIdentity_13 : ∀ ζ v, fderiv ℂ existsDifferentiableOnMetric ζ v = t • v := by
    intro ζ v
    rw [(hHasFDerivAtEqBy ζ).fderiv]
    simp [Complex.coe_smul]
  set W' : Space n → ℝ := fun ζ => W (existsDifferentiableOnMetric ζ) with homogeneousComponentInProof
  have hW' : ExpConditionClosedBallCondition (ball 0 4) W' := by
    obtain ⟨⟨hUpperSemicontinuousOnIdentity, hbdd⟩, spanUniv_33⟩ := hW
    refine ⟨⟨hUpperSemicontinuousOnIdentity.comp hContinuousEqContinuousConst_2.continuousOn hBallEqBy_4, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨b, hb⟩ := hbdd (existsDifferentiableOnMetric y) (hBallEqBy_4 y hy)
      exact ⟨b, (hContinuousEqContinuousConst_2.tendsto y).eventually hb⟩
    · intro y v hvImpl
      have key : ∀ ζ : ℂ, existsDifferentiableOnMetric (y + ζ • v) = existsDifferentiableOnMetric y + ζ • (t • v) := by
        intro ζ
        simp only [existsDifferentiableOnMetric, smul_add, add_assoc, smul_comm t ζ v]
      have := spanUniv_33 (existsDifferentiableOnMetric y) (t • v) (fun ζ hζ => by rw [← key]; exact hBallEqBy_4 _ (hvImpl ζ hζ))
      simpa only [W', key] using this
  set G : Space n → ℝ := fun x => -1 * S x + L * detIdentity (x - a) + -c with circleMapInProof_7
  have hContDiffIdentity_2 : ContDiff ℝ 2 (fun x : Space n => detIdentity (x - a)) :=
    contDiffGt.comp (contDiff_id.sub contDiff_const)
  have hG2Impl : ∀ x ∈ ball a (8 * s), ContDiffAt ℝ 2 G x := by
    intro x hx
    have hS2 : ContDiffAt ℝ 2 S x := (hS x hx).1.of_le (by norm_cast)
    exact ((contDiffAt_const.mul hS2).add (contDiffAt_const.mul hContDiffIdentity_2.contDiffAt)).add contDiffAt_const
  have hFderivEqDetIdentity : ∀ x u, fderivInProof (fun x : Space n => detIdentity (x - a)) x u = detIdentity u := by
    intro x u
    have hfd : HasFDerivAt (𝕜 := ℂ) (fun x : Space n => x - a) (ContinuousLinearMap.id ℂ (Space n)) x :=
      (hasFDerivAt_id x).sub_const a
    have han : AnalyticAt ℂ (fun x : Space n => x - a) x :=
      (ContinuousLinearMap.id ℂ (Space n)).analyticAt x |>.sub analyticAt_const
    have := hL.2.1 (Space n) (Space n) detIdentity (fun x : Space n => x - a) x u
      contDiffGt.contDiffAt han
    rw [hfd.fderiv] at this
    simp only [ContinuousLinearMap.id_apply] at this
    rw [show (fun x : Space n => detIdentity (x - a)) = detIdentity ∘ (fun x : Space n => x - a) from rfl, this]
    exact (hL.2.2.2 n (x - a) u).1
  have hFderivIdentity_17 : ∀ x ∈ ball a (8 * s), ∀ u, fderivInProof G x u = -1 * fderivInProof S x u + L * detIdentity u := by
    intro x hx u
    have hS2 : ContDiffAt ℝ 2 S x := (hS x hx).1.of_le (by norm_cast)
    rw [circleMapInProof_7, fderivIdentity_101 hS2 hContDiffIdentity_2.contDiffAt (-1) L (-c) u, hFderivEqDetIdentity]
  set Q : Space n → ℝ := fun ζ => G (existsDifferentiableOnMetric ζ) with hcposInProof_4
  have hQ : ∀ z ∈ ball (0 : Space n) 4, ContDiffAt ℝ 2 Q z ∧ ∀ v, 0 ≤ fderivInProof Q z v := by
    intro z hz
    have hx := hBallEqBy_4 z hz
    have hContDiffEqContDiffConst_2 : ContDiff ℝ 2 existsDifferentiableOnMetric := contDiff_const.add (contDiff_id.const_smul t)
    refine ⟨(hG2Impl _ hx).comp z hContDiffEqContDiffConst_2.contDiffAt, fun v => ?_⟩
    · have := hL.2.1 (Space n) (Space n) G existsDifferentiableOnMetric z v (hG2Impl _ hx) (hAnalyticAtEqBy_5 z)
      rw [show Q = G ∘ existsDifferentiableOnMetric from rfl, this, hFderivIdentity_13, spaceContinuousLinearMapEq, hFderivIdentity_17 _ hx]
      have h1 := (hS _ hx).2 v
      have : 0 ≤ -1 * fderivInProof S (existsDifferentiableOnMetric z) v + L * detIdentity v := by linarith
      positivity
  have hk := IsMinFilterUpperSemicontinuousAtTheory.hdiscUpperSemicontinuousWithinAt hP isOpen_ball hW' hQ
  have hDetIdentityEqBy_2 : ∀ ζ ∈ ball (0 : Space n) 4, L * detIdentity (existsDifferentiableOnMetric ζ - a) ≤ c := by
    intro ζ hζ
    rw [mem_ball, dist_zero_right] at hζ
    have h1 := detIdentityLePow ζ t 4 hζ.le
    simp only [existsDifferentiableOnMetric, add_sub_cancel_left]
    calc L * detIdentity (t • ζ) ≤ L * (t ^ 2 * (n * 4 ^ 2)) := mul_le_mul_of_nonneg_left h1 hL0Impl
      _ = c := by rw [submoduleInProof_696, adicAbvAddLeMax_2]; ring
  have hAevalDistinct_11 : ∀ ζ, (W' + Q) ζ = W (existsDifferentiableOnMetric ζ) - S (existsDifferentiableOnMetric ζ) + L * detIdentity (existsDifferentiableOnMetric ζ - a) - c := by
    intro ζ; simp only [Pi.add_apply, W', Q, G]; ring
  have hENNRealGt := hE (W' + Q) hk (fun y hy => by
      rw [hAevalDistinct_11]; have := hBallMembership_2 _ (hBallEqBy_4 y hy); have := hDetIdentityEqBy_2 y hy; linarith)
    (by
      rw [hAevalDistinct_11]
      have h0 : existsDifferentiableOnMetric 0 = a := by simp [existsDifferentiableOnMetric]
      rw [h0, sub_self]
      have : detIdentity (0 : Space n) = 0 := by simp [detIdentity]
      rw [this]; linarith)
  rw [MapAddLeftEqSelfRestrictSmulTheory.ballEqENNReal _ a ht]
  refine mul_le_mul' le_rfl (le_trans ?_ hENNRealGt)
  unfold eNNRealLeMetric
  refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Pi.one_apply, one_mul, hAevalDistinct_11]
  apply Real.exp_le_exp.2
  have := hDetIdentityEqBy_2 ζ (ball_subset_ball (by norm_num) hζ)
  simp only [existsDifferentiableOnMetric] at this ⊢
  linarith

end Arithmetic.Hyperbolic.FderivAddConstContDiffIdTheory
