import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.NormLeDetIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.DerivExpFderivFunIdTheory

open Arithmetic.Hyperbolic Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.NegDefDivNegIffTheory

variable {n : ℕ}

theorem contDiffGt : ContDiff ℝ ∞ (fun v : Space n => detIdentity v) := by
  unfold detIdentity
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ i)

theorem expCondition_12 {Ω : Set (Space n)} {w : Space n → ℝ} (mvPowerSeriesPderiv : IsOpen Ω)
    (hw : ContinuousOn w Ω) : ExpCondition Ω w := by
  refine ⟨hw.upperSemicontinuousOn, fun y hy => ⟨w y - 1, ?_⟩⟩
  exact ((hw.continuousAt (mvPowerSeriesPderiv.mem_nhds hy)).eventually (lt_mem_nhds (sub_one_lt (w y)))).mono
    fun z hz => hz.le

theorem expConditionContinuousOn (hP : SpaceIsOpenCondition_4) {Ω : Set (Space n)} {w : Space n → ℝ} (mvPowerSeriesPderiv : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hBallMembership_4 : ∀ y ∈ Ω, ∀ u, 0 ≤ fderivInProof w y u) : ExpConditionClosedBallCondition Ω w := by
  refine (hP n Ω w mvPowerSeriesPderiv (expCondition_12 mvPowerSeriesPderiv hw.continuousOn)).1 ?_
  intro y hy ψ hψ hmax u
  have hwy : ContDiffAt ℝ 2 w y := (hw.contDiffAt (mvPowerSeriesPderiv.mem_nhds hy)).of_le (by simp)
  exact (hBallMembership_4 y hy u).trans (fderivBound_5 hwy (hψ.contDiffAt.of_le (by simp)) hmax u)

theorem subIdentity_255 (hL : SpaceContDiffAtCondition) (y x u : Space n) : fderivInProof (fun z => detIdentity (z - y)) x u = detIdentity u := by
  have h := hL.2.1 (Space n) (Space n) detIdentity (fun z => z - y) x u
    ((contDiffGt (n := n)).contDiffAt.of_le (by simp)) (analyticAt_id.sub analyticAt_const)
  have hd : fderiv ℂ (fun z : Space n => z - y) x = ContinuousLinearMap.id ℂ (Space n) := by
    rw [fderiv_sub_const, fderiv_fun_id]
  rw [hd] at h
  simpa [Function.comp_def, hL.2.2.2 n] using h

theorem starLeMul (x u : Space n) : ‖star x ⬝ᵥ u‖ ^ 2 ≤ detIdentity x * detIdentity u := by
  have h1 : ‖star x ⬝ᵥ u‖ ≤ ∑ i, ‖x i‖ * ‖u i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h3 : (∑ i, ‖x i‖ * ‖u i‖) ^ 2 ≤ detIdentity x * detIdentity u := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun i => ‖x i‖) (fun i => ‖u i‖)
    simpa [detIdentity] using this
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h3

theorem logNonneg_46 (hL : SpaceContDiffAtCondition) {ε : ℝ} (hε : 0 < ε) (x u : Space n) :
    0 ≤ fderivInProof (fun z => Real.log (detIdentity z + ε ^ 2)) x u := by
  have hN : 0 ≤ detIdentity x := Finset.sum_nonneg fun i _ => by positivity
  have hpos : 0 < detIdentity x + ε ^ 2 := by positivity
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => Real.log (t + ε ^ 2)) (detIdentity x) :=
    (Real.contDiffAt_log.mpr hpos.ne').comp (detIdentity x) (contDiffAt_id.add contDiffAt_const)
  have h := hL.2.2.1 (Space n) (fun t : ℝ => Real.log (t + ε ^ 2)) detIdentity x u
    ((contDiffGt (n := n)).contDiffAt.of_le (by simp)) hχ
  have hd1Impl : deriv (fun t : ℝ => Real.log (t + ε ^ 2)) = fun t => (t + ε ^ 2)⁻¹ := by
    funext t
    rw [deriv_comp_add_const, Real.deriv_log]
  have hd2Impl : deriv (deriv fun t : ℝ => Real.log (t + ε ^ 2)) (detIdentity x) = -((detIdentity x + ε ^ 2) ^ 2)⁻¹ := by
    rw [hd1Impl, deriv_comp_add_const, deriv_inv]
  rw [show (fun z => Real.log (detIdentity z + ε ^ 2)) = (fun t : ℝ => Real.log (t + ε ^ 2)) ∘ detIdentity from rfl, h,
    hd2Impl, hd1Impl, (hL.2.2.2 n x u).1, (hL.2.2.2 n x u).2]
  have hcs := starLeMul x u
  have hu : 0 ≤ detIdentity u := Finset.sum_nonneg fun i _ => by positivity
  have key : detIdentity x * detIdentity u ≤ (detIdentity x + ε ^ 2) * detIdentity u := by nlinarith
  rw [neg_mul, ← sub_eq_add_neg, sub_nonneg]
  calc ((detIdentity x + ε ^ 2) ^ 2)⁻¹ * ‖star x ⬝ᵥ u‖ ^ 2 ≤ ((detIdentity x + ε ^ 2) ^ 2)⁻¹ * ((detIdentity x + ε ^ 2) * detIdentity u) :=
        mul_le_mul_of_nonneg_left (hcs.trans key) (by positivity)
    _ = (detIdentity x + ε ^ 2)⁻¹ * detIdentity u := by field_simp

theorem unfoldFderivEq {f₁ f₂ : Space n → ℝ} {y : Space n} (h : f₁ =ᶠ[𝓝 y] f₂) (u : Space n) :
    fderivInProof f₁ y u = fderivInProof f₂ y u := by
  unfold fderivInProof
  rw [h.fderiv.fderiv_eq]

private def spaceInProof_21 : ℂ →L[ℂ] Space 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ

theorem logEqZero_2 (hL : SpaceContDiffAtCondition) {w : ℂ} (hw : w ≠ 0) (c : ℂ) :
    fderivInProof (fun z : ℂ => Real.log (‖z‖ ^ 2)) w c = 0 := by
  set ι := spaceInProof_21
  have hN : (fun z : ℂ => ‖z‖ ^ 2) = detIdentity ∘ ι := by
    funext z
    simp [detIdentity, ι, spaceInProof_21]
  have hBallMembership_4 : fderivInProof (fun z : ℂ => ‖z‖ ^ 2) w c = ‖c‖ ^ 2 := by
    rw [hN, hL.2.1 ℂ (Space 1) detIdentity ι w c ((contDiffGt (n := 1)).contDiffAt.of_le (by simp))
      (ι.analyticAt w), ι.fderiv, (hL.2.2.2 1 (ι w) (ι c)).1]
    simp [detIdentity, ι, spaceInProof_21]
  have hG : Differentiable ℝ (fun p : Space 1 => (detIdentity p : ℂ)) :=
    (ofRealCLM.contDiff.comp (contDiffGt (n := 1))).differentiable (by simp)
  have hdel : endInProof_2 (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) w c = star (ι w) ⬝ᵥ ι c := by
    rw [← (hL.2.2.2 1 (ι w) (ι c)).2]
    have hcomp : (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) = (fun p : Space 1 => (detIdentity p : ℂ)) ∘ (ι.restrictScalars ℝ) := by
      funext z
      simp [detIdentity, ι, spaceInProof_21]
    unfold endInProof_2
    rw [hcomp, fderiv_comp w (hG _) (ι.restrictScalars ℝ).differentiableAt, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      map_smul]
  have hvalImpl : ‖star (ι w) ⬝ᵥ ι c‖ ^ 2 = ‖w‖ ^ 2 * ‖c‖ ^ 2 := by
    simp [dotProduct, ι, spaceInProof_21, mul_pow]
  have hpos : 0 < ‖w‖ ^ 2 := by positivity
  have h := hL.2.2.1 ℂ Real.log (fun z : ℂ => ‖z‖ ^ 2) w c ((contDiff_norm_sq ℂ).contDiffAt)
    (Real.contDiffAt_log.mpr hpos.ne')
  rw [show (fun z : ℂ => Real.log (‖z‖ ^ 2)) = Real.log ∘ (fun z : ℂ => ‖z‖ ^ 2) from rfl, h, hBallMembership_4]
  rw [hdel, hvalImpl, Real.deriv_log', deriv_inv]
  field_simp
  ring

theorem expGt_25 (hL : SpaceContDiffAtCondition) (hH : SpaceIsOpenCondition) (hP : SpaceIsOpenCondition_4) {Ω : Set (Space n)}
    (mvPowerSeriesPderiv : IsOpen Ω) {h : Space n → ℂ} (hh : DifferentiableOn ℂ h Ω) {v : Space n → ℝ}
    (hvImpl : ContDiffOn ℝ ∞ v Ω) {Λ : ℝ} (hΛ : ∀ x ∈ Ω, ∀ u, fderivInProof v x u ≤ Λ * detIdentity u) (y : Space n) :
    ExpConditionClosedBallCondition Ω (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * detIdentity (z - y))) := by
  have han : AnalyticOnNhd ℂ h Ω := ((hH n Ω mvPowerSeriesPderiv).1 h hh).1
  have hhs : ContDiffOn ℝ ∞ h Ω := fun z hz =>
    ((han z hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have hContDiffEqContDiffId : ContDiff ℝ ∞ (fun z : Space n => detIdentity (z - y)) := contDiffGt.comp (contDiff_id.sub contDiff_const)
  have hE : ContDiffOn ℝ ∞ (fun z => -v z + Λ * detIdentity (z - y)) Ω :=
    hvImpl.neg.add (contDiffOn_const.mul hContDiffEqContDiffId.contDiffOn)
  have hW : ContDiffOn ℝ ∞ (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * detIdentity (z - y))) Ω :=
    ((contDiff_norm_sq ℂ).comp_contDiffOn hhs).mul (Real.contDiff_exp.comp_contDiffOn hE)
  refine expConditionContinuousOn hP mvPowerSeriesPderiv hW fun z hz u => ?_
  have hznImpl : Ω ∈ 𝓝 z := mvPowerSeriesPderiv.mem_nhds hz
  have hCommuteIdentity : ContDiffAt ℝ 2 (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * detIdentity (z - y))) z :=
    (hW.contDiffAt hznImpl).of_le (by simp)
  by_cases h0 : h z = 0
  · refine fderivNonneg_3 hCommuteIdentity (Filter.Eventually.of_forall fun x => ?_) u
    dsimp only
    rw [h0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · set f₁ : Space n → ℝ := fun x => Real.log (‖h x‖ ^ 2)
    set f₂ : Space n → ℝ := fun x => (-1) * v x
    set f₃ : Space n → ℝ := fun x => Λ * detIdentity (x - y)
    have botInProof_2 : ContDiffAt ℝ 2 h z := (hhs.contDiffAt hznImpl).of_le (by simp)
    have hpos : 0 < ‖h z‖ ^ 2 := by positivity
    have hContDiffAtIdentity_5 : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (‖w‖ ^ 2)) (h z) :=
      (Real.contDiffAt_log.mpr hpos.ne').comp (h z) (contDiff_norm_sq ℂ).contDiffAt
    have h₁ : ContDiffAt ℝ 2 f₁ z := hContDiffAtIdentity_5.comp z botInProof_2
    have hValuationEqOne_3 : ContDiffAt ℝ 2 v z := (hvImpl.contDiffAt hznImpl).of_le (by simp)
    have h₂ : ContDiffAt ℝ 2 f₂ z := contDiffAt_const.mul hValuationEqOne_3
    have h₃ : ContDiffAt ℝ 2 f₃ z := contDiffAt_const.mul (hContDiffEqContDiffId.contDiffAt.of_le (by simp))
    have heq : (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * detIdentity (z - y))) =ᶠ[𝓝 z]
        Real.exp ∘ (f₁ + (f₂ + f₃)) := by
      filter_upwards [(han z hz).continuousAt.eventually_ne h0] with x hx
      have hx2 : 0 < ‖h x‖ ^ 2 := by positivity
      simp only [Function.comp_apply, Pi.add_apply, f₁, f₂, f₃, Real.exp_add, Real.exp_log hx2]
      congr 2
      ring_nf
    rw [unfoldFderivEq heq u, hL.2.2.1 (Space n) Real.exp (f₁ + (f₂ + f₃)) z u (h₁.add (h₂.add h₃)) Real.contDiff_exp.contDiffAt,
      Real.deriv_exp, Real.deriv_exp, addIdentity_29 (g := f₂ + f₃) h₁ (h₂.add h₃), addIdentity_29 h₂ h₃]
    have l₁ : fderivInProof f₁ z u = 0 := by
      rw [show f₁ = (fun w : ℂ => Real.log (‖w‖ ^ 2)) ∘ h from rfl,
        hL.2.1 (Space n) ℂ _ h z u hContDiffAtIdentity_5 (han z hz), logEqZero_2 hL h0]
    have l₂ : fderivInProof f₂ z u = -fderivInProof v z u := by
      rw [mulIdentity_61 hValuationEqOne_3]; ring
    have l₃ : fderivInProof f₃ z u = Λ * detIdentity u := by
      rw [mulIdentity_61 (hContDiffEqContDiffId.contDiffAt.of_le (by simp)), subIdentity_255 hL]
    rw [l₁, l₂, l₃]
    have := hΛ z hz u
    have hex := Real.exp_pos ((f₁ + (f₂ + f₃)) z)
    have : 0 ≤ Real.exp ((f₁ + (f₂ + f₃)) z) * (0 + (-fderivInProof v z u + Λ * detIdentity u)) :=
      mul_nonneg hex.le (by linarith)
    nlinarith [sq_nonneg ‖endInProof_2 (fun x => (((f₁ + (f₂ + f₃)) x : ℝ) : ℂ)) z u‖]

end Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.DerivExpFderivFunIdTheory
